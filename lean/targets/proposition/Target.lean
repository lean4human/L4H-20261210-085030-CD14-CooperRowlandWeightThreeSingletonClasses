import Mathlib

abbrev CRGenerator := Fin 2
abbrev CRLetter := CRGenerator × Bool
abbrev CRWord := List CRLetter
abbrev CRFreeGroup := FreeGroup CRGenerator

/-- The sign bit is true for a positive letter. -/
def crLetterValue (letter : CRLetter) : CRFreeGroup :=
  if letter.2 then FreeGroup.of letter.1 else (FreeGroup.of letter.1)⁻¹

def crWordValue : CRWord → CRFreeGroup
  | [] => 1
  | letter :: rest => crLetterValue letter * crWordValue rest

def crInverseLetter (letter : CRLetter) : CRLetter :=
  (letter.1, !letter.2)

/-- Consecutive pairs on the circle, including the pair across the boundary. -/
def crCyclicPairs : CRWord → List (CRLetter × CRLetter)
  | [] => []
  | letter :: rest => (letter :: rest).zip (rest ++ [letter])

/-- Count a two-letter subword and its inverse with cyclic indexing. -/
def crPairCount (word : CRWord) (x y : CRLetter) : ℕ :=
  if word.length < 2 then 0
  else
    ((crCyclicPairs word).filter fun pair =>
      (pair == (x, y)) || (pair == (crInverseLetter y, crInverseLetter x))).length

def crRootWord (word : CRWord) : Prop :=
  let aa := crPairCount word (0, true) (0, true)
  let bb := crPairCount word (1, true) (1, true)
  let ab := Int.ofNat (crPairCount word (0, true) (1, true))
  let abInv := Int.ofNat (crPairCount word (0, true) (1, false))
  (∀ pair ∈ crCyclicPairs word, pair.2 ≠ crInverseLetter pair.1) ∧
    Int.natAbs (ab - abInv) = aa ∧ aa = bb

def crWeight (word : CRWord) : ℕ :=
  min ((word.filter fun letter => letter.1 == 0).length)
      ((word.filter fun letter => letter.1 == 1).length)

def crAutomorphismOrbit (w : CRFreeGroup) : Set CRFreeGroup :=
  {v | ∃ φ : CRFreeGroup ≃* CRFreeGroup, φ w = v}

/-- A representative is minimal if every spelling of every orbit member is at least as long. -/
def crMinimalRepresentative (W : Set CRFreeGroup) (word : CRWord) : Prop :=
  ∀ other : CRWord, crWordValue other ∈ W → word.length ≤ other.length

/-- A signed permutation followed by an inner automorphism gives the vertex relation. -/
def crSameVertex (w v : CRFreeGroup) : Prop :=
  ∃ σ : CRFreeGroup ≃* CRFreeGroup, ∃ π : Equiv.Perm CRGenerator,
    ∃ signs : CRGenerator → Bool,
      (∀ i, σ (FreeGroup.of i) = crLetterValue (π i, signs i)) ∧
      ∃ g : CRFreeGroup, g * σ w * g⁻¹ = v

def crWeightThreeSingletonClasses (n : ℕ) : Set (Set CRFreeGroup) :=
  {W | ∃ word : CRWord,
    W = crAutomorphismOrbit (crWordValue word) ∧
    word.length = n ∧
    crWeight word = 3 ∧
    crMinimalRepresentative W word ∧
    (∀ other : CRWord, crWordValue other ∈ W → ¬ crRootWord other) ∧
    (∀ other : CRWord, crWordValue other ∈ W → other.length = n →
      crSameVertex (crWordValue word) (crWordValue other))}

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 7 ≤ n → Nat.card (↥(crWeightThreeSingletonClasses n)) = 3 * n - 11
