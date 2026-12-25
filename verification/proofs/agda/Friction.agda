-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath)
--
-- Proposal: a possible core for friction types, not the agreed definition.
--
-- SOURCE NOTE. On 2026-12-25 this repository held no definition of
-- friction at all: it is an unfilled template (README.adoc line 4 is
-- still `= {{PROJECT_NAME}}`, docs/status/PROOF-STATUS.adoc says "No
-- claims yet"). The only source is the repository name. So the core below
-- is a PROPOSAL, not a transcription: a flow is skip, one friction point
-- (`ask`), sequence, or choice; a friction type is an upper bound on the
-- friction points met on any run.
--
-- Checked here (no library, no postulate):
--   sound      a typed bound holds for every run
--   cost-typed, worst   `cost` is a derivable bound, and some run meets it
--   least      so `cost p` is the least derivable bound
--   typed⇔     p ⊢ n  exactly when  cost p ≤ n
--   seq-law    friction adds under sequence: cost (p ⨾ q) ≡ cost p + cost q
--   unit laws  skip is a two-sided unit for typing
--   not-free   refutation: ask ⨾ ask does NOT have friction bound 1
--              (sequence is not idempotent on friction)

module Friction where

infix  4 _≡_ _≤_ _⊢_ _⇓_
infixr 5 _⨾_ _∣_
infixl 6 _+_

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

data ⊥ : Set where

record ⊤ : Set where
  constructor tt

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

_+_ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

max : ℕ → ℕ → ℕ
max zero    n       = n
max (suc m) zero    = suc m
max (suc m) (suc n) = suc (max m n)

-- Order by recursion, so no proof below matches on an indexed family of
-- numbers (keeps the file clean under --cubical-compatible -W error).
_≤_ : ℕ → ℕ → Set
zero  ≤ n     = ⊤
suc m ≤ zero  = ⊥
suc m ≤ suc n = m ≤ n

≤-refl : ∀ n → n ≤ n
≤-refl zero    = tt
≤-refl (suc n) = ≤-refl n

≤-trans : ∀ a b c → a ≤ b → b ≤ c → a ≤ c
≤-trans zero    b       c       p q = tt
≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

≤-suc : ∀ x y → x ≤ y → x ≤ suc y
≤-suc zero    y       p = tt
≤-suc (suc x) (suc y) p = ≤-suc x y p

≤-stepr : ∀ a b c → a ≤ b → a ≤ c + b
≤-stepr a b zero    p = p
≤-stepr a b (suc c) p = ≤-suc a (c + b) (≤-stepr a b c p)

+-mono : ∀ a b c d → a ≤ b → c ≤ d → a + c ≤ b + d
+-mono zero    b       c d p q = ≤-stepr c d b q
+-mono (suc a) (suc b) c d p q = +-mono a b c d p q

+-zero : ∀ n → n + zero ≡ n
+-zero zero    = refl
+-zero (suc n) with n + zero | +-zero n
... | _ | refl = refl

max-left : ∀ m n → m ≤ max m n
max-left zero    n       = tt
max-left (suc m) zero    = ≤-refl m
max-left (suc m) (suc n) = max-left m n

max-right : ∀ m n → n ≤ max m n
max-right zero    n       = ≤-refl n
max-right (suc m) zero    = tt
max-right (suc m) (suc n) = max-right m n

max-case : ∀ m n → (max m n ≡ m) ⊎ (max m n ≡ n)
max-case zero    n    = inr refl
max-case (suc m) zero = inl refl
max-case (suc m) (suc n) with max m n | max-case m n
... | _ | inl refl = inl refl
... | _ | inr refl = inr refl

-- Flows
data Flow : Set where
  skip : Flow
  ask  : Flow                 -- one friction point
  _⨾_  : Flow → Flow → Flow   -- sequence
  _∣_  : Flow → Flow → Flow   -- choice

-- Friction typing: p ⊢ n, "p meets at most n friction points"
data _⊢_ : Flow → ℕ → Set where
  t-skip : skip ⊢ zero
  t-ask  : ask ⊢ suc zero
  t-seq  : ∀ {p q m n} → p ⊢ m → q ⊢ n → p ⨾ q ⊢ m + n
  t-alt  : ∀ {p q n}   → p ⊢ n → q ⊢ n → p ∣ q ⊢ n
  t-sub  : ∀ {p m n}   → p ⊢ m → m ≤ n → p ⊢ n

-- Runs: p ⇓ k, "some run of p meets exactly k friction points".
-- Defined by recursion on the flow.
data Split (A B : ℕ → Set) (k : ℕ) : Set where
  split : ∀ {i j} → A i → B j → k ≡ i + j → Split A B k

_⇓_ : Flow → ℕ → Set
skip    ⇓ k = k ≡ zero
ask     ⇓ k = k ≡ suc zero
(p ⨾ q) ⇓ k = Split (p ⇓_) (q ⇓_) k
(p ∣ q) ⇓ k = (p ⇓ k) ⊎ (q ⇓ k)

sound : ∀ {p n} k → p ⊢ n → p ⇓ k → k ≤ n
sound k t-skip refl = tt
sound k t-ask  refl = tt
sound k (t-seq {m = m} {n = n} a b) (split {i} {j} x y refl) =
  +-mono i m j n (sound i a x) (sound j b y)
sound k (t-alt a b) (inl x) = sound k a x
sound k (t-alt a b) (inr y) = sound k b y
sound k (t-sub {m = m} {n = n} a le) r = ≤-trans k m n (sound k a r) le

cost : Flow → ℕ
cost skip    = zero
cost ask     = suc zero
cost (p ⨾ q) = cost p + cost q
cost (p ∣ q) = max (cost p) (cost q)

cost-typed : ∀ p → p ⊢ cost p
cost-typed skip    = t-skip
cost-typed ask     = t-ask
cost-typed (p ⨾ q) = t-seq (cost-typed p) (cost-typed q)
cost-typed (p ∣ q) =
  t-alt (t-sub (cost-typed p) (max-left  (cost p) (cost q)))
        (t-sub (cost-typed q) (max-right (cost p) (cost q)))

worst : ∀ p → p ⇓ cost p
worst skip    = refl
worst ask     = refl
worst (p ⨾ q) = split (worst p) (worst q) refl
worst (p ∣ q) with max (cost p) (cost q) | max-case (cost p) (cost q)
... | _ | inl refl = inl (worst p)
... | _ | inr refl = inr (worst q)

least : ∀ {p n} → p ⊢ n → cost p ≤ n
least {p} d = sound (cost p) d (worst p)

record _⇔_ (A B : Set) : Set where
  field
    to   : A → B
    from : B → A

typed⇔ : ∀ p n → (p ⊢ n) ⇔ (cost p ≤ n)
typed⇔ p n = record { to = least ; from = t-sub (cost-typed p) }

-- Friction adds under sequence, and is the larger branch under choice.
seq-law : ∀ p q → cost (p ⨾ q) ≡ cost p + cost q
seq-law p q = refl

alt-law : ∀ p q → cost (p ∣ q) ≡ max (cost p) (cost q)
alt-law p q = refl

-- skip is a unit for typing, on both sides.
unit-left : ∀ p n → (skip ⨾ p ⊢ n) ⇔ (p ⊢ n)
unit-left p n = record
  { to   = λ d → t-sub (cost-typed p) (least d)
  ; from = λ d → t-seq t-skip d }

unit-right : ∀ p n → (p ⨾ skip ⊢ n) ⇔ (p ⊢ n)
unit-right p n = record
  { to   = λ d → t-sub (cost-typed p) (back (least d))
  ; from = λ d → t-sub (t-seq (cost-typed p) t-skip) (forth (least d)) }
  where
  back : cost p + zero ≤ n → cost p ≤ n
  back le with cost p + zero | +-zero (cost p)
  ... | _ | refl = le
  forth : cost p ≤ n → cost p + zero ≤ n
  forth le with cost p + zero | +-zero (cost p)
  ... | _ | refl = le

-- Refutation: sequence is not free. Two asks cannot be typed at bound 1.
not-free : ask ⨾ ask ⊢ suc zero → ⊥
not-free d = least d
