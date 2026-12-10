import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/- The definitions follow the TrureTuring formalization at
   127a4c4469f9961df7d842b65d95551a569210a7. -/

/-- A permutation of length `k` and its set of shaded grid cells. -/
structure UlfarssonMeshBasis.Pattern where
  k : ℕ
  p : Equiv.Perm (Fin k)
  R : Set (Fin (k + 1) × Fin (k + 1))

/-- Select positions in increasing order with the relative values of the pattern.
Each unselected point must lie outside the shaded cells. -/
def UlfarssonMeshBasis.Occurs (P : UlfarssonMeshBasis.Pattern)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ e : Fin P.k ↪o Fin n,
    (∀ i j : Fin P.k, σ (e i) < σ (e j) ↔ P.p i < P.p j) ∧
    ∀ x : Fin n, x ∉ Set.range e → ∀ c ∈ P.R,
      ¬ (c.1.val = (Finset.univ.filter fun i : Fin P.k => e i < x).card ∧
          c.2.val = (Finset.univ.filter fun i : Fin P.k => σ (e i) < σ x).card)

/-- The permutations of all lengths that avoid every member of `P`. -/
def UlfarssonMeshBasis.Av (P : Set UlfarssonMeshBasis.Pattern) :
    Set (Σ n : ℕ, Equiv.Perm (Fin n)) :=
  {σ | ∀ q ∈ P, ¬ UlfarssonMeshBasis.Occurs q σ.2}

/-- A basis is inclusion-minimal among pattern sets with the given avoidance set. -/
def UlfarssonMeshBasis.IsBasis (A : Set (Σ n : ℕ, Equiv.Perm (Fin n)))
    (P : Set UlfarssonMeshBasis.Pattern) : Prop :=
  UlfarssonMeshBasis.Av P = A ∧ ∀ Q ⊆ P, UlfarssonMeshBasis.Av Q = A → Q = P

/-- The union of the alternating subgroups, including the empty permutation. -/
def UlfarssonMeshBasis.Alt : Set (Σ n : ℕ, Equiv.Perm (Fin n)) :=
  {σ | Equiv.Perm.sign σ.2 = 1}

/-- Ulfarsson, arXiv:2411.17778v1, p. 8, Conjecture 2.4.2. -/
def wishpool_target_prop : Prop :=
  ∀ P : Set UlfarssonMeshBasis.Pattern, UlfarssonMeshBasis.IsBasis UlfarssonMeshBasis.Alt P →
    P = {q | q.R = Set.univ ∧ Equiv.Perm.sign q.p ≠ 1}
