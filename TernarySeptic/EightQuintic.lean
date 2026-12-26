import TernarySeptic.EightInterior
import TernarySeptic.Secants

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 700000

noncomputable section
namespace TernarySeptic.Interior
open MvPolynomial Double

/-- A plane of cubics through t in the span of the double line system
and one extra cubic has the double line as its quadratic factor. -/
private theorem double_factor {P R A : Polynomial} {t : Pt}
    (hP : P.IsHomogeneous 1) (hp : Prime P) (hn : ¬ P ∣ R)
    (hA : A.IsHomogeneous 2)
    (h : ∀ M : Polynomial, M.IsHomogeneous 1 → eval t M = 0 →
      ∃ a : ℂ, P * P ∣ A * M - C a * R) :
    ∃ b : ℂ, A = P * P * C b := by
  obtain ⟨x, hx, hx'⟩ := Secant.exists_on_line hp hn
  have hd (M : Polynomial) (hM : M.IsHomogeneous 1) (hm : eval t M = 0)
      (hz : eval x (A * M) = 0) : P * P ∣ A * M := by
    obtain ⟨a, ha⟩ := h M hM hm
    have he : eval x (A * M - C a * R) = 0 := by
      obtain ⟨B, hB⟩ := ha
      rw [hB, map_mul, map_mul, hx, zero_mul, zero_mul]
    rw [map_sub, hz, map_mul, eval_C, zero_sub, neg_eq_zero] at he
    rw [(mul_eq_zero.mp he).resolve_right hx', map_zero, zero_mul, sub_zero] at ha
    exact ha
  have ha : P ∣ A := by
    obtain ⟨M, hM, hm, hmt, hmx⟩ := nonzero_line_through t x
    have hs := squarefree_of_linear hM hm
    have hh := hd M hM hmt (by rw [map_mul, hmx, mul_zero])
    by_contra hnd
    have hr : IsRelPrime (P * P) A := by
      rw [← sq]
      exact (hp.irreducible.isRelPrime_iff_not_dvd.mpr hnd).pow_left
    exact hp.not_unit (hs P (hr.dvd_of_dvd_mul_left hh))
  obtain ⟨L, hL, hlt, hnl⟩ := exists_line_not_dvd hp t
  have hz : eval x A = 0 := by
    obtain ⟨U, he⟩ := ha
    rw [he, map_mul, hx, zero_mul]
  have hh := hd L hL hlt (by rw [map_mul, hz, zero_mul])
  have hr : IsRelPrime (P * P) L := by
    rw [← sq]
    exact (hp.irreducible.isRelPrime_iff_not_dvd.mpr hnl).pow_left
  obtain ⟨B, hB⟩ := hr.dvd_of_dvd_mul_right hh
  have he := congrArg (homogeneousComponent 2) hB
  rw [homogeneousComponent_of_mem hA, if_pos rfl,
    homogeneousComponent_mul_left (le_refl 2) (hP.mul hP), Nat.sub_self,
    homogeneousComponent_zero] at he
  exact ⟨_, he⟩

def Cubics (G P R : Polynomial) : Prop :=
  ∀ H : Polynomial, Apolar G 3 H → ∃ a : ℂ, P * P ∣ H - C a * R

theorem quintic_base {G P R : Polynomial} {p t : Pt} {c : ℂ}
    (hP : P.IsHomogeneous 1) (hpr : Prime P) (hn : ¬ P ∣ R)
    (hp : p ≠ 0)
    (hg : ∀ B : Polynomial, B.IsHomogeneous 5 → secondPolar G P B = c * eval p B)
    (hk : Cubics G P R)
    (ht : t ≠ 0) (hb : IsBasePoint (pairing G) 2 5 t) :
    ∃ r : ℂ, r ≠ 0 ∧ t = r • p := by
  obtain ⟨A, ha⟩ : ∃ A, Lifts G 2 A t := (lift_iff (pairing G) 2 5 t).mpr hb
  obtain ⟨b, he⟩ := double_factor (t := t) hP hpr hn ha.1
    (fun M hM hm => hk _ (apolar_of_lift_times_line (by decide) ha hM hm))
  have hr : ∃ r : ℂ, t = r • p := by
    apply on_ray hp
    intro L hL hl
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ht
    change t j ≠ 0 at hj
    have hh := ha.2 _ (hL.mul (isHomogeneous_X_pow j 4))
    have he' : pairing G (P * P * (L * X j ^ 4)) = c * eval p (L * X j ^ 4) :=
      hg _ (hL.mul (isHomogeneous_X_pow j 4))
    rw [he, mul_comm (P * P), mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_smul,
      he', map_mul, hl, zero_mul, mul_zero, smul_zero, map_mul, map_pow, eval_X] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right (pow_ne_zero _ hj)
  obtain ⟨r, hr⟩ := hr
  exact ⟨r, fun e => ht (hr.trans (by rw [e, zero_smul])), hr⟩

private theorem quintic_lift {G : Polynomial} {p v : Pt}
    (h : ∀ B : Polynomial, Apolar G 5 B → tangentEval p v B = 0) :
    ∃ A : Polynomial, A.IsHomogeneous 2 ∧ ∀ B : Polynomial, B.IsHomogeneous 5 →
      pairing G (A * B) = tangentEval p v B := by
  let L := (tangentEval p v).comp (homogeneousSubmodule (Fin 3) ℂ 5).subtype
  have hL : L ∈ LinearMap.range (contraction (pairing G) 2 5) := by
    rw [contraction_range, Submodule.mem_dualAnnihilator]
    intro B hB
    apply h B.val
    refine ⟨B.property, ?_⟩
    intro D hD
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hB) (⟨D, hD⟩ : Forms 2)
  obtain ⟨D, he⟩ := hL
  refine ⟨D.val, D.property, fun B hB => ?_⟩
  exact LinearMap.congr_fun he (⟨B, hB⟩ : Forms 5)

theorem quintic_radial {G P R : Polynomial} {p v : Pt} {c : ℂ}
    (hP : P.IsHomogeneous 1) (hpr : Prime P) (hn : ¬ P ∣ R)
    (hp : p ≠ 0) (hc : c ≠ 0)
    (hg : ∀ B : Polynomial, B.IsHomogeneous 5 → secondPolar G P B = c * eval p B)
    (hk : Cubics G P R)
    (h : ∀ B : Polynomial, Apolar G 5 B → tangentEval p v B = 0) :
    ∃ r : ℂ, v = r • p := by
  obtain ⟨A, hA, ha⟩ := quintic_lift h
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hp
  change p j ≠ 0 at hj
  have hdiv (M : Polynomial) (hM : M.IsHomogeneous 1) (hm : eval p M = 0) :
      ∃ a : ℂ, P * P ∣ A * M - C a * R := by
    let T := C (tangentEval p v M / (c * p j)) * X j
    have hT : T.IsHomogeneous 1 := isHomogeneous_C_mul_X _ _
    have he : c * eval p T = tangentEval p v M := by
      unfold T
      rw [map_mul, eval_C, eval_X, mul_left_comm, div_mul_cancel₀ _ (mul_ne_zero hc hj)]
    have he' : Apolar G 3 (A * M - P * P * T) := by
      refine ⟨(hA.mul hM).sub ((hP.mul hP).mul hT), ?_⟩
      intro B hB
      have hh : pairing G (P * P * (T * B)) = c * eval p (T * B) :=
        hg _ (hT.mul hB)
      rw [sub_mul, map_sub, mul_assoc A, mul_assoc (P * P), ha _ (hM.mul hB),
        tangent_mul hm, hh, map_mul, ← mul_assoc c, he, sub_self]
    obtain ⟨a, hq⟩ := hk _ he'
    rw [sub_right_comm] at hq
    exact ⟨a, (dvd_sub_left (dvd_mul_right (P * P) T)).mp hq⟩
  obtain ⟨b, he⟩ := double_factor hP hpr hn hA hdiv
  apply radial hp
  intro L hL hl
  have hh := ha _ (hL.mul (isHomogeneous_X_pow j 4))
  have he' : pairing G (P * P * (L * X j ^ 4)) = c * eval p (L * X j ^ 4) :=
    hg _ (hL.mul (isHomogeneous_X_pow j 4))
  rw [he, mul_comm (P * P), mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_smul,
    he', map_mul, hl, zero_mul, mul_zero, smul_zero, tangent_mul hl, map_pow, eval_X] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_right (pow_ne_zero _ hj)

end TernarySeptic.Interior
end
