import TernarySeptic.InteriorSmooth
import TernarySeptic.SimpleBase

/-!
# Two powers for a nondegenerate binary quadratic

Choose a nonisotropic line U avoiding the finitely many forbidden
directions and their orthogonal partners. A second independent
orthogonal line V gives a diagonalization with both directions allowed.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

noncomputable section
namespace TernarySeptic.Mixed
open MvPolynomial Module Double

private abbrev Pt := Fin 3 → ℂ

private def row (g : Functional) (U : Polynomial) : Pt := fun i => g (U * X i)

private theorem row_eval (g : Functional) (U : Polynomial) {D : Polynomial}
    (hD : D.IsHomogeneous 1) : eval (row g U) D = g (U*D) := by
  refine homogeneous_succ_induction (k := 0) (fun A => eval (row g U) A = g (U*A))
    ?_ ?_ ?_ D hD
  · change eval (row g U) 0 = g (U*0)
    rw [mul_zero, map_zero, map_zero]
  · intro A B ha hb
    change eval (row g U) (A+B) = g (U*(A+B))
    rw [map_add, mul_add, map_add, ha, hb]
  · intro i T hT
    change eval (row g U) (X i * T) = g (U*(X i*T))
    have ht := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hT.totalDegree_le)
    rw [ht, map_mul, eval_X, eval_C, ← mul_assoc, mul_comm (U * X i),
      ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
    exact mul_comm _ _

private theorem choose_nonisotropic {g : Functional} {P : Polynomial}
    (hp : Prime P)
    (hk : ∀ D : Polynomial, D.IsHomogeneous 1 →
      (∀ T : Polynomial, T.IsHomogeneous 1 → g (D*T) = 0) → P ∣ D)
    {ι : Type} [Finite ι] (L : ι → Functional)
    (hl : ∀ i, ∃ D : Polynomial, D.IsHomogeneous 1 ∧ L i D ≠ 0) :
    ∃ U : Polynomial, U.IsHomogeneous 1 ∧ g (U*U) ≠ 0 ∧ ∀ i, L i U ≠ 0 := by
  classical
  obtain ⟨V,hV,_,hn⟩ := exists_line_not_dvd hp 0
  let M : Option ι → Functional :=
    fun i => i.elim (g.comp (LinearMap.mul ℂ Polynomial V)) L
  have hex (i : Option ι) : ∃ D : Polynomial, D.IsHomogeneous 1 ∧ M i D ≠ 0 := by
    cases i with
    | none =>
      by_contra! h
      exact hn (hk V hV h)
    | some i => exact hl i
  let E (i : Option ι) := (M i).comp (homogeneousSubmodule (Fin 3) ℂ 1).subtype
  have he (i : Option ι) : ∃ D ∈ (⊤ : Submodule ℂ (Forms 1)), E i D ≠ 0 := by
    obtain ⟨D,hD,hd⟩ := hex i
    exact ⟨⟨D,hD⟩,Submodule.mem_top,hd⟩
  obtain ⟨U,_,hu⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (K := ℂ) (M := Forms 1) (ι := Option ι) ⊤ E he
  have hUV : g (V * U.val) ≠ 0 := hu none
  obtain ⟨s,hs⟩ := SimpleQuarticBase.exceptions L U.val V (fun i => Or.inl (hu (some i)))
  obtain ⟨t,ht⟩ := ((s.finite_toSet.union (s.finite_toSet.image Neg.neg)).union
    (Set.finite_singleton (0 : ℂ))).exists_notMem
  have ht₀ : t ≠ 0 := fun h => ht (Or.inr h)
  have ht₁ : t ∉ s := fun h => ht (Or.inl (Or.inl h))
  have ht₂ : -t ∉ s := fun h => ht (Or.inl (Or.inr ⟨-t,h,neg_neg _⟩))
  by_contra! h
  have hU : U.val.IsHomogeneous 1 := U.property
  have hzero (c : ℂ) (hc : c ∉ s) :
      g ((U.val + C c * V)*(U.val + C c * V)) = 0 := by
    by_contra hnz
    obtain ⟨i,hi⟩ := h _ (hU.add (hV.C_mul c)) hnz
    exact hs c hc i hi
  have eqc (c : ℂ) (hc : c ∉ s) :
      g (U.val * U.val) + 2 * c * g (V * U.val) + c^2 * g (V*V) = 0 := by
    have e := hzero c hc
    rw [show (U.val + C c * V)*(U.val + C c * V) =
      U.val * U.val + C c * (V * U.val) + C c * (V * U.val) + C (c^2) * (V*V) by
        rw [map_pow]
        ring] at e
    simp only [← MvPolynomial.smul_eq_C_mul, map_add, map_smul, smul_eq_mul] at e
    linear_combination e
  apply mul_ne_zero ht₀ hUV
  linear_combination (eqc t ht₁ - eqc (-t) ht₂) / 4

private theorem orthogonal_sum {g : Functional} {P U V : Polynomial}
    (hP : P.IsHomogeneous 1) (hp : Prime P)
    (hg : ∀ D : Polynomial, D.IsHomogeneous 1 → g (P*D) = 0)
    (hU : U.IsHomogeneous 1) (hV : V.IsHomogeneous 1)
    (hu : g (U*U) ≠ 0) (hv : ¬ P ∣ V) (ho : g (U*V) = 0)
    (D : Polynomial) (hD : D.IsHomogeneous 2) :
    ∃ b : ℂ, g D = eval (row g U) D / g (U*U) + b ∧ eval (row g V) D = g (V*V) * b := by
  let x := row g U
  let y := row g V
  have hx : x ≠ 0 := by
    intro h
    have e := eval_smul_of_homogeneous hU x 0
    rw [zero_smul, zero_pow one_ne_zero, zero_mul, ← h] at e
    exact hu ((row_eval g U hU).symm.trans e)
  have hxp : eval x P = 0 := by rw [row_eval _ _ hP, mul_comm, hg _ hU]
  have hyp : eval y P = 0 := by rw [row_eval _ _ hP, mul_comm, hg _ hV]
  have hxu : eval x U = g (U*U) := row_eval _ _ hU
  have hyv : eval y V = g (V*V) := row_eval _ _ hV
  have hyu : eval y U = 0 := by rw [row_eval _ _ hU, mul_comm, ho]
  have hxv : eval x V = 0 := (row_eval _ _ hV).trans ho
  let a := eval x D / (g (U*U) * g (U*U))
  have hz : eval x (D - C a * (U*U)) = 0 := by
    rw [map_sub, map_mul, map_mul, eval_C, hxu]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (mul_ne_zero hu hu)).symm
  obtain ⟨B,T,hB,hT,e⟩ := ray (d := 1) (by decide) hx hP hp hxp hV hxv hv
    (hD.sub ((hU.mul hU).C_mul a)) hz
  refine ⟨eval y T, ?_, ?_⟩
  · have h := congrArg g e
    rw [map_sub, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul, map_add,
      hg _ hB, zero_add, ← row_eval _ _ hT, sub_eq_iff_eq_add] at h
    rw [h, add_comm]
    unfold a x y
    field_simp
  · have h := congrArg (eval y) e
    rw [map_sub, map_mul, map_mul, hyu, zero_mul, mul_zero, sub_zero, map_add,
      map_mul, map_mul, hyp, zero_mul, zero_add, hyv] at h
    exact h

/-- A rank-two binary quadratic is a sum of two squares avoiding any
specified proper closed subset of its projective line. -/
theorem binary_pair {g : Functional} {P W : Polynomial} {d : ℕ}
    (hP : P.IsHomogeneous 1) (hp : Prime P)
    (hg : ∀ D : Polynomial, D.IsHomogeneous 1 → g (P*D) = 0)
    (hk : ∀ D : Polynomial, D.IsHomogeneous 1 →
      (∀ T : Polynomial, T.IsHomogeneous 1 → g (D*T) = 0) → P ∣ D)
    (hW : W.IsHomogeneous d) (hn : ¬ P ∣ W) :
    ∃ (x y : Fin 3 → ℂ) (u v : ℂ), eval x P = 0 ∧ eval y P = 0 ∧
      eval x W ≠ 0 ∧ eval y W ≠ 0 ∧ u ≠ 0 ∧
      ∀ D : Polynomial, D.IsHomogeneous 2 → g D = u * eval x D - v * eval y D := by
  classical
  have hw : W ≠ 0 := fun e => hn (e.symm ▸ dvd_zero P)
  obtain ⟨s,hs,hcover⟩ := finite_projective_intersection hP hW hp.ne_zero hw
    (hp.irreducible.isRelPrime_iff_not_dvd.mpr hn)
  choose T hT hz hnd using fun z : s => exists_line_not_dvd hp z.val
  let L : (↥s ⊕ ↥s) → Functional := Sum.elim
    (fun z => (aeval (R := ℂ) z.val).toLinearMap)
    (fun z => g.comp (LinearMap.mul ℂ Polynomial (T z)))
  have hl (i : ↥s ⊕ ↥s) : ∃ D : Polynomial, D.IsHomogeneous 1 ∧ L i D ≠ 0 := by
    rcases i with z | z
    · obtain ⟨k,hk'⟩ := Function.ne_iff.mp (hs z.val z.property).1
      refine ⟨X k,isHomogeneous_X ℂ k,?_⟩
      change eval z.val (X k) ≠ 0
      rw [eval_X]
      exact hk'
    · by_contra! h
      exact hnd z (hk _ (hT z) h)
  obtain ⟨U,hU,hu,hgood⟩ := choose_nonisotropic hp hk L hl
  let x := row g U
  obtain ⟨V,hV,hxv,hv⟩ := exists_line_not_dvd hp x
  let y := row g V
  have ho : g (U*V) = 0 := (row_eval _ _ hV).symm.trans hxv
  have hx : x ≠ 0 := by
    intro h
    have e := eval_smul_of_homogeneous hU x 0
    rw [zero_smul, zero_pow one_ne_zero, zero_mul, ← h] at e
    exact hu ((row_eval g U hU).symm.trans e)
  have hy : y ≠ 0 := by
    intro h
    apply hv
    apply hk _ hV
    intro D hD
    have e := eval_smul_of_homogeneous hD y 0
    rw [zero_smul, zero_pow one_ne_zero, zero_mul, ← h] at e
    exact (row_eval g V hD).symm.trans e
  have hxp : eval x P = 0 := by rw [row_eval _ _ hP, mul_comm, hg _ hU]
  have hyp : eval y P = 0 := by rw [row_eval _ _ hP, mul_comm, hg _ hV]
  have hvv : g (V*V) ≠ 0 := by
    obtain ⟨k,hk'⟩ := Function.ne_iff.mp hy
    change y k ≠ 0 at hk'
    obtain ⟨b,_,hb⟩ := orthogonal_sum hP hp hg hU hV hu hv ho _ (isHomogeneous_X_pow k 2)
    intro h
    rw [map_pow, eval_X, h, zero_mul] at hb
    exact pow_ne_zero _ hk' hb
  refine ⟨x,y,(g (U*U))⁻¹,-(g (V*V))⁻¹,hxp,hyp,?_,?_,inv_ne_zero hu,?_⟩
  · intro h
    obtain ⟨z,hz',c,_,hxc⟩ := hcover x hx hxp h
    let i : s := ⟨z,hz'⟩
    apply hgood (.inr i)
    change g (T i * U) = 0
    rw [mul_comm, ← row_eval _ _ (hT i)]
    change eval x (T i) = 0
    rw [hxc, eval_smul_of_homogeneous (hT i), show eval z (T i) = 0 from hz i, mul_zero]
  · intro h
    obtain ⟨z,hz',c,hc,hyc⟩ := hcover y hy hyp h
    have he : eval y U = 0 := by rw [row_eval _ _ hU, mul_comm, ho]
    rw [hyc, eval_smul_of_homogeneous hU] at he
    exact hgood (.inl ⟨z,hz'⟩) ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hc))
  · intro D hD
    obtain ⟨b,hb,he⟩ := orthogonal_sum hP hp hg hU hV hu hv ho D hD
    unfold x y
    rw [hb, he, neg_mul, sub_neg_eq_add, inv_mul_cancel_left₀ hvv, div_eq_mul_inv,
      mul_comm (eval (row g U) D)]

end TernarySeptic.Mixed
end
