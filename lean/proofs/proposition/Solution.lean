-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S3.Combinatorics.MeshPattern.UlfarssonAlternatingMeshBasis

open D5.S3.Combinatorics.MeshPattern.UlfarssonAlternatingMeshBasis

private def meshPatternEquiv : UlfarssonMeshBasis.Pattern ≃ MeshPattern where
  toFun q := ⟨q.k, q.p, q.R⟩
  invFun q := ⟨q.k, q.p, q.R⟩
  left_inv q := by cases q <;> rfl
  right_inv q := by cases q <;> rfl

private theorem avoidance_preimage (P : Set UlfarssonMeshBasis.Pattern) :
    Av (Set.preimage meshPatternEquiv.symm P) = UlfarssonMeshBasis.Av P := by
  apply Set.ext
  intro σ
  change
    (∀ q : MeshPattern, meshPatternEquiv.symm q ∈ P → ¬ Occurs q σ.2) ↔
      (∀ q : UlfarssonMeshBasis.Pattern, q ∈ P → ¬ UlfarssonMeshBasis.Occurs q σ.2)
  constructor
  · intro avoids q hq occurrence
    have hmem : meshPatternEquiv.symm (meshPatternEquiv q) ∈ P := by
      simpa only [Equiv.symm_apply_apply] using hq
    exact avoids (meshPatternEquiv q) hmem occurrence
  · intro avoids q hq occurrence
    exact avoids (meshPatternEquiv.symm q) hq occurrence

theorem wishpool_solution : wishpool_target_prop := by
  intro P basis
  let upstreamPatterns : Set MeshPattern := Set.preimage meshPatternEquiv.symm P
  have upstreamBasis : IsBasis Alt upstreamPatterns := by
    refine ⟨(avoidance_preimage P).trans basis.1, ?_⟩
    intro Q subset avoidance
    let pulledBack : Set UlfarssonMeshBasis.Pattern := Set.preimage meshPatternEquiv Q
    have pullback_eq : Set.preimage meshPatternEquiv.symm pulledBack = Q := by
      apply Set.ext
      intro q
      change meshPatternEquiv (meshPatternEquiv.symm q) ∈ Q ↔ q ∈ Q
      simp only [Equiv.apply_symm_apply]
    have localSubset : pulledBack ⊆ P := by
      intro q hq
      have upstreamMem : meshPatternEquiv q ∈ Q := hq
      have hmem : meshPatternEquiv.symm (meshPatternEquiv q) ∈ P := subset upstreamMem
      simpa only [Equiv.symm_apply_apply] using hmem
    have localAvoidance : UlfarssonMeshBasis.Av pulledBack = UlfarssonMeshBasis.Alt := by
      rw [← avoidance_preimage pulledBack, pullback_eq]
      exact avoidance
    calc
      Q = Set.preimage meshPatternEquiv.symm pulledBack := pullback_eq.symm
      _ = upstreamPatterns := congrArg (Set.preimage meshPatternEquiv.symm)
        (basis.2 pulledBack localSubset localAvoidance)
  have upstreamTheorem := D5.S3.Combinatorics.MeshPattern.UlfarssonAlternatingMeshBasis.result
  unfold D5.S3.Combinatorics.MeshPattern.UlfarssonAlternatingMeshBasis.claim at upstreamTheorem
  have upstreamConclusion := upstreamTheorem upstreamPatterns upstreamBasis
  apply Set.ext
  intro q
  have member_iff : meshPatternEquiv q ∈ upstreamPatterns ↔ q ∈ P := by
    change meshPatternEquiv.symm (meshPatternEquiv q) ∈ P ↔ q ∈ P
    simp only [Equiv.symm_apply_apply]
  rw [upstreamConclusion] at member_iff
  exact member_iff.symm
