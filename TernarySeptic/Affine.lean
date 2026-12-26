import TernarySeptic.Basic

set_option autoImplicit false
set_option warningAsError true

namespace TernarySeptic
open MvPolynomial

/-- Closure under affine combinations, allowing a translate of a linear system. -/
def AffineFamily (S : Set Polynomial) : Prop :=
  ∀ U ∈ S, ∀ V ∈ S, ∀ c : ℂ, U + C c * (V - U) ∈ S

theorem affine_avoid {S : Set Polynomial} (h : AffineFamily S) (hs : S.Nonempty)
    (u : Finset (Fin 3 → ℂ))
    (ht : ∀ p ∈ u, ∃ A ∈ S, eval p A ≠ 0) :
    ∃ A ∈ S, ∀ p ∈ u, eval p A ≠ 0 := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    obtain ⟨A, hA⟩ := hs
    exact ⟨A, hA, by simp⟩
  | insert p u _ ih =>
    obtain ⟨A, hA, ha⟩ := ih (fun x hx => ht x (Finset.mem_insert_of_mem hx))
    obtain ⟨B, hB, hb⟩ := ht p (Finset.mem_insert_self _ _)
    let T (x : Fin 3 → ℂ) := {t : ℂ | eval x (A + C t * (B - A)) = 0}
    have hf (x : Fin 3 → ℂ) (hx : x ∈ insert p u) : (T x).Finite := by
      by_cases e : eval x (B - A) = 0
      · have hax : eval x A ≠ 0 := by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rw [map_sub, sub_eq_zero] at e
            exact e ▸ hb
          · exact ha x hx'
        apply (Set.finite_empty).subset
        intro t hzero
        change eval x (A + C t * (B - A)) = 0 at hzero
        rw [map_add, map_mul, e, mul_zero, add_zero] at hzero
        exact (hax hzero).elim
      · apply (Set.finite_singleton (-eval x A / eval x (B - A))).subset
        intro t hzero
        change eval x (A + C t * (B - A)) = 0 at hzero
        rw [map_add, map_mul, eval_C] at hzero
        exact (eq_div_iff e).mpr (eq_neg_of_add_eq_zero_right hzero)
    obtain ⟨t, ht'⟩ := ((insert p u).finite_toSet.biUnion hf).exists_notMem
    refine ⟨_, h A hA B hB t, ?_⟩
    intro x hx he
    exact ht' (Set.mem_iUnion₂.mpr ⟨x, hx, he⟩)

end TernarySeptic
