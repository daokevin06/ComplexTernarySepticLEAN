import TernarySeptic.SimpleQuintic

/-!
# A residual cubic with one prescribed base point

For p off the line L = 0 use the apolar equations L²U and L⁴V,
where U and V are independent lines through p. Varying the cubic
by L²U ensures it is reduced and transverse to L⁴V at p.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

noncomputable section
namespace TernarySeptic.Double
open MvPolynomial

private def line (p : Fin 3 → ℂ) (k i : Fin 3) : Polynomial :=
  C (p k) * X i - C (p i) * X k

private theorem line_hom (p : Fin 3 → ℂ) (k i : Fin 3) : (line p k i).IsHomogeneous 1 :=
  (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)

private theorem line_zero (p : Fin 3 → ℂ) (k i : Fin 3) : eval p (line p k i) = 0 := by
  rw [line, map_sub, map_mul, map_mul, eval_C, eval_C, eval_X, eval_X, mul_comm, sub_self]

private theorem slope {k i j : Fin 3} (hj : j ≠ k) (p : Fin 3 → ℂ) (L : Polynomial)
    (n : ℕ) :
    eval p (pderiv j (L^n * line p k i)) = eval p L ^ n * (if j = i then p k else 0) := by
  rw [pderiv_mul, map_add, map_mul, map_mul, line_zero, mul_zero, zero_add, map_pow]
  by_cases he : j = i
  · subst i
    rw [line, map_sub, pderiv_C_mul, pderiv_C_mul, pderiv_X_self,
      pderiv_X_of_ne (Ne.symm hj), mul_zero, sub_zero, mul_one, eval_C, if_pos rfl]
  · rw [line, map_sub, pderiv_C_mul, pderiv_C_mul, pderiv_X_of_ne (Ne.symm he),
      pderiv_X_of_ne (Ne.symm hj), mul_zero, mul_zero, sub_zero, map_zero, if_neg he]

private theorem base_on_ray {F L : Polynomial} {p y : Fin 3 → ℂ} {k : Fin 3}
    (hk : p k ≠ 0) (hy : y ≠ 0) (hLy : eval y L ≠ 0)
    (h5 : ∀ N : Polynomial, N.IsHomogeneous 1 → eval p N = 0 → Apolar F 5 (L^4*N))
    (hb : IsBasePoint (pairing F) 2 5 y) :
    ∃ c : ℂ, c ≠ 0 ∧ y = c • p := by
  have he : y = (y k / p k) • p := by
    funext i
    have ha := h5 _ (line_hom p k i) (line_zero p k i)
    have hz := hb _ ha.1 (fun D hD => (congrArg (pairing F) (mul_comm D _)).trans (ha.2 D hD))
    rw [map_mul, map_pow] at hz
    have h := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 4 hLy)
    rw [line, map_sub, map_mul, map_mul, eval_C, eval_C, eval_X, eval_X, sub_eq_zero] at h
    change y i = y k / p k * p i
    apply mul_left_cancel₀ hk
    rw [h, ← mul_assoc, mul_comm (p k) (y k / p k), div_mul_cancel₀ _ hk, mul_comm]
  exact ⟨_, fun e => hy (he.trans (by rw [e, zero_smul])), he⟩

private theorem perturb {F L Q U : Polynomial} (hp : Prime L)
    (hu : U.IsHomogeneous 1) (hq : Apolar F 3 Q) (hn : ¬ L ∣ Q)
    (hT : Apolar F 3 (L^2*U))
    (K : Polynomial →ₗ[ℂ] ℂ) (hK : K (L^2*U) ≠ 0) :
    ∃ R : Polynomial, Apolar F 3 R ∧ Squarefree R ∧ K R ≠ 0 := by
  have ht : L^2*U ≠ 0 := fun e => hK (by rw [e, map_zero])
  have hs := squarefree_of_linear hu (mul_ne_zero_iff.mp ht).2
  have hi : ∀ c : ℂ, Q ≠ C c * (L^2*U) := by
    intro c e
    apply hn
    rw [e, sq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right L L) U) _
  obtain ⟨i, hw⟩ := exists_wronskian ht hi
  have hw' : Q * pderiv i (L^2*U) - L^2*U * pderiv i Q ≠ 0 :=
    fun e => hw (sub_eq_zero.mpr (sub_eq_zero.mp e).symm)
  have hcommon (D : Polynomial) (h1 : D*D ∣ Q) (h2 : D*D ∣ L^2*U) : IsUnit D := by
    have hc : IsRelPrime (L^2) Q := (hp.irreducible.isRelPrime_iff_not_dvd.mpr hn).pow_left
    have hd : IsRelPrime (D*D) (L^2) := by
      intro d hx hy
      exact hc hy (hx.trans h1)
    exact hs _ (hd.dvd_of_dvd_mul_left h2)
  obtain ⟨t,ht'⟩ := ((pencil_squarefree hw' hcommon).union
    (Set.finite_singleton (-K Q / K (L^2*U)))).exists_notMem
  refine ⟨_, hq.pencil hT t, Classical.byContradiction (fun e => ht' (Or.inl e)), ?_⟩
  intro e
  rw [map_add, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul] at e
  exact ht' (Or.inr ((eq_div_iff hK).mpr (eq_neg_of_add_eq_zero_right e)))

theorem off_line_intersection {F L Q : Polynomial} {p : Fin 3 → ℂ}
    (hF : Septic F) (hL : L.IsHomogeneous 1) (hp : Prime L) (he : eval p L ≠ 0)
    (hq : Apolar F 3 Q) (hn : ¬ L ∣ Q)
    (h3 : ∀ N : Polynomial, N.IsHomogeneous 1 → eval p N = 0 → Apolar F 3 (L^2*N))
    (h5 : ∀ N : Polynomial, N.IsHomogeneous 1 → eval p N = 0 → Apolar F 5 (L^4*N))
    (hfree : ∀ y : Fin 3 → ℂ, y ≠ 0 → IsBasePoint (pairing F) 2 5 y → eval y L ≠ 0) :
    RankLE F 15 := by
  have hpn : p ≠ 0 := by
    intro h
    apply he
    have hm := eval_smul_of_homogeneous hL p 0
    rw [zero_smul, zero_pow one_ne_zero, zero_mul, ← h] at hm
    exact hm
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hpn
  change p k ≠ 0 at hk
  obtain ⟨i,j,hi,hj,hij⟩ : ∃ i j : Fin 3, i ≠ k ∧ j ≠ k ∧ i ≠ j := by
    fin_cases k
    · exact ⟨1,2, by decide⟩
    · exact ⟨0,2, by decide⟩
    · exact ⟨0,1, by decide⟩
  let A := L^4 * line p k j
  let K := SimpleQuarticBase.minor p j i A
  have hK : K (L^2 * line p k i) ≠ 0 := by
    change eval p (pderiv j (L^4 * line p k j) * pderiv i (L^2 * line p k i) -
      pderiv i (L^4 * line p k j) * pderiv j (L^2 * line p k i)) ≠ 0
    rw [map_sub, map_mul (eval p), map_mul (eval p), slope hj, slope hi, slope hi, slope hj,
      if_pos rfl, if_pos rfl, if_neg hij, mul_zero, zero_mul, sub_zero]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ he) hk) (mul_ne_zero (pow_ne_zero _ he) hk)
  obtain ⟨R,hr,hs,hkr⟩ := perturb hp (line_hom p k i) hq hn
    (h3 _ (line_hom p k i) (line_zero p k i)) K hK
  apply rankLE_of_simple_quintic_base hF hr hs
  intro y hy _ hb
  obtain ⟨c,hc,rfl⟩ := base_on_ray hk hy (hfree y hy hb) h5 hb
  have ha : Apolar F 5 A := h5 _ (line_hom p k j) (line_zero p k j)
  refine ⟨A,ha,i,j,?_⟩
  have hd := ((homogeneous_pderiv (by decide : 1 ≤ 3) hr.1 i).mul
    (homogeneous_pderiv (by decide : 1 ≤ 5) ha.1 j)).sub
    ((homogeneous_pderiv (by decide : 1 ≤ 3) hr.1 j).mul
      (homogeneous_pderiv (by decide : 1 ≤ 5) ha.1 i))
  rw [eval_smul_of_homogeneous hd, mul_comm (pderiv i R), mul_comm (pderiv j R)]
  exact mul_ne_zero (pow_ne_zero _ hc) hkr

end TernarySeptic.Double
end
