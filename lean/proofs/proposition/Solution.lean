-- trureturing-ref: 6c7958c1a9364a81a5d84f1ec67bd3484a2915ea
import Target
import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.Classification

open D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments

private theorem feasible_iff_threeNodeLengths {p L : ℕ} :
    L ∈ ThreeNodeOrnament.feasibleLengths p ↔ L ∈ threeNodeLengths p := by
  constructor
  · rintro ⟨hL, n, offset, labels⟩
    let : NeZero L := ⟨by omega⟩
    let G : Digraph (Fin n) := ⊥
    let g (i : Fin n) : ℤ := i.val + 1
    have hg : D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14.IsDDMLabeling G g :=
      edgeless_ddm n
    have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
    have ho : WeightedSum.CycleLabel n offset := labels
    have ho' : WeightedSum.CycleLabel (Fintype.card (Fin n)) offset := by simpa using ho
    obtain ⟨h, hh⟩ := (WeightedSum.exists_cycleLabel_iff_attachment hL hG hg).mp ⟨offset, ho'⟩
    exact ⟨hL, Fin n, inferInstance, G, g, h, hG, hg, hh⟩
  · rintro ⟨hL, V, _, G, g, h, hG, hg, hh⟩
    let : NeZero L := ⟨by omega⟩
    obtain ⟨offset, ho⟩ := (WeightedSum.exists_cycleLabel_iff_attachment hL hG hg).mpr ⟨h, hh⟩
    exact ⟨hL, Fintype.card V, offset, ho⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro p hp
  have h := threeNode_minimum_lengths_ge_four hp
  exact ⟨feasible_iff_threeNodeLengths.mpr h.1,
    fun _ hL => h.2 (feasible_iff_threeNodeLengths.mp hL)⟩
