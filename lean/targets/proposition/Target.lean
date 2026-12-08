import Mathlib

open scoped BigOperators

abbrev ThreeNodeOrnament.Positions (p L : ℕ) := Fin p × Fin L

/-- The base order cancels in the incoming label minus the outgoing label. -/
def ThreeNodeOrnament.cycleWeight {p L : ℕ} [NeZero L]
    (offset : ThreeNodeOrnament.Positions p L → ℤ)
    (x : ThreeNodeOrnament.Positions p L) : ℤ :=
  offset (x.1, x.2 - 1) - offset (x.1, x.2 + 1)

/-- Each distinct nonzero absolute weight uses the base vertex with that label. -/
def ThreeNodeOrnament.attachmentLabels {p L : ℕ} [NeZero L]
    (offset : ThreeNodeOrnament.Positions p L → ℤ) : Finset ℤ :=
  (Finset.univ.image fun x => |ThreeNodeOrnament.cycleWeight offset x|).erase 0

/-- Sum the actual labels of the cycle vertices of signed internal weight a. -/
def ThreeNodeOrnament.labelSum {p L : ℕ} [NeZero L] (n : ℕ)
    (offset : ThreeNodeOrnament.Positions p L → ℤ) (a : ℤ) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x => ThreeNodeOrnament.cycleWeight offset x = a),
    ((n : ℤ) + offset x)

/-- Feasible lengths for p disjoint cycles at exactly three sites under the unshifted sum.
The base order n is existential. An edgeless base realizes any balanced labeling. -/
def ThreeNodeOrnament.feasibleLengths (p : ℕ) : Set ℕ :=
  {L | ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ (n : ℕ) (offset : ThreeNodeOrnament.Positions p L → ℤ),
      Set.BijOn offset Set.univ
        (Set.Icc (1 : ℤ) (Fintype.card (ThreeNodeOrnament.Positions p L) : ℤ)) ∧
      (ThreeNodeOrnament.attachmentLabels offset).card = 3 ∧
      ∀ a ∈ ThreeNodeOrnament.attachmentLabels offset,
        a ≤ (n : ℤ) ∧
          ThreeNodeOrnament.labelSum n offset a = ThreeNodeOrnament.labelSum n offset (-a)}

def ThreeNodeOrnament.minimumLength (p : ℕ) : ℕ :=
  if 4 ∣ p ∨ (Odd p ∧ 7 ≤ p) then 3 else 4

/-- The exact minimum common length for every cycle count p ≥ 4. -/
def wishpool_target_prop : Prop :=
  ∀ p : ℕ, 4 ≤ p →
    IsLeast (ThreeNodeOrnament.feasibleLengths p) (ThreeNodeOrnament.minimumLength p)
