import TernarySeptic.TripleSection
import TernarySeptic.ResidualLift
import TernarySeptic.ResidualRank
import TernarySeptic.ResidualChoice

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 220000

noncomputable section
namespace TernarySeptic
open MvPolynomial OnePower

namespace Residual

private theorem add_multiple {F R L B : Polynomial}
    (hr : Apolar F 5 R) (hL : L.IsHomogeneous 1) (hb : Apolar F 4 B) :
    Apolar F 5 (R + L * B) := by
  refine ⟨hr.1.add (hL.mul hb.1), ?_⟩
  intro D hd
  rw [add_mul, map_add, hr.2 D hd, zero_add, mul_comm L B, mul_assoc]
  exact hb.2 _ (hL.mul hd)

/-- A quartic with triple contact at the marked point cuts out a
reduced residual intersection of length at most seventeen. -/
theorem triple_contact_bound {F P L U N : Polynomial} {p : Fin 3 → ℂ}
    (hF : Septic F) (hP : P.IsHomogeneous 1) (hp : Prime P)
    (hL : L.IsHomogeneous 1) (hpl : ¬ P ∣ L)
    (hgen : ∀ D, Apolar F 3 D → ∃ c : ℂ, D = C c * (P * P * P))
    (hn : p ≠ 0) (hpz : eval p P = 0) (hlz : eval p L = 0)
    (he : Lifts F 3 (P * P * L) p)
    (hb : ∀ x : Fin 3 → ℂ, x ≠ 0 → IsBasePoint (pairing F) 3 4 x →
      ∃ c : ℂ, c ≠ 0 ∧ x = c • p)
    (hu : U.IsHomogeneous 3) (hN : N.IsHomogeneous 1) (hun : eval p U ≠ 0)
    (hqa : Apolar F 4 (P * U + L ^ 3 * N)) (hsqa : Squarefree (P * U + L ^ 3 * N)) :
    RankLE F 17 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  change p j ≠ 0 at hj
  let H : Polynomial := X j ^ 2
  let A := L * (L * N)
  let q := P * U + L * A
  have hH : H.IsHomogeneous 2 := isHomogeneous_X_pow _ _
  have hA : A.IsHomogeneous 3 := hL.mul (hL.mul hN)
  have hl : L ≠ 0 := fun e => hpl (e.symm ▸ dvd_zero P)
  have hlp := prime_of_line hL hl
  have eq : P * U + L ^ 3 * N = q := by unfold q A; ring
  rw [eq] at hqa hsqa
  have hc : IsRelPrime q L := by
    apply IsRelPrime.symm
    apply hlp.irreducible.isRelPrime_iff_not_dvd.mpr
    intro h
    have hd : L ∣ P * U := (dvd_add_left (dvd_mul_right L A)).mp h
    rcases hlp.dvd_or_dvd hd with hd' | ⟨V,hv⟩
    · exact hlp.not_unit ((hp.irreducible.isRelPrime_iff_not_dvd.mpr hpl) hd' (dvd_refl L))
    exact hun (by rw [hv, map_mul, hlz, zero_mul])
  have hz : pairing F (A * H * (P * P)) = 0 := by
    rw [show A * H * (P * P) = P * P * L * (L * N * H) by unfold A; ring,
      he.2 _ ((hL.mul hN).mul hH), map_mul, map_mul, hlz, zero_mul, zero_mul]
  obtain ⟨B,_,hr,hs⟩ := solve hP hp hL hpl hu hA hqa hgen hH hz
  let R := U * H + L * B
  let S := P * B - A * H
  have hpr : eval p R ≠ 0 := by
    unfold R H
    rw [map_add, map_mul, map_mul, hlz, zero_mul, add_zero, map_pow, eval_X]
    exact mul_ne_zero hun (pow_ne_zero _ hj)
  have hR (x : Fin 3 → ℂ) (hx : x ≠ 0) (hxP : eval x P = 0) (hxL : eval x L = 0) :
      eval x R ≠ 0 := by
    have hm (M : Polynomial) (hM : M.IsHomogeneous 1) (hm : eval p M = 0) :
        eval x M = 0 := by
      obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
      change x k ≠ 0 at hk
      obtain ⟨V,W,_,_,hv⟩ := Double.ray (d := 1) (by decide) hn hP hp hpz hL hlz hpl
        (hM.mul (isHomogeneous_X ℂ k)) (by rw [map_mul, hm, zero_mul])
      have h := congrArg (eval x) hv
      rw [map_mul, eval_X, map_add, map_mul, map_mul, hxP, hxL, zero_mul, zero_mul, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hk
    obtain ⟨c,rfl⟩ := Interior.on_ray hn hm
    have hcn : c ≠ 0 := fun e => hx (by rw [e, zero_smul])
    rw [eval_smul_of_homogeneous hr.1]
    exact mul_ne_zero (pow_ne_zero _ hcn) hpr
  have hb' (x : Fin 3 → ℂ) (hx : x ≠ 0) (h : IsBasePoint (pairing F) 3 4 x) :
      eval x P = 0 ∧ eval x L = 0 := by
    obtain ⟨c,_,rfl⟩ := hb x hx h
    rw [eval_smul_of_homogeneous hP, eval_smul_of_homogeneous hL, hpz, hlz, mul_zero]
    exact ⟨rfl,rfl⟩
  obtain ⟨D,hd,hcop,htr,hout⟩ := Residual.choose hP hL hl hqa.1 hsqa hr.1 hs.1 hc hb' hR
  have hqz : eval p q = 0 := by
    unfold q
    rw [map_add, map_mul, map_mul, hpz, hlz, zero_mul, zero_mul, add_zero]
  have hrn : eval p (R + L * D) ≠ 0 := by
    rw [map_add, map_mul, hlz, zero_mul, add_zero]
    exact hpr
  have hrel : L * (S + P * D) = P * (R + L * D) - q * H := by
    unfold S R q
    ring
  exact Residual.rank hF hP hp hL hpl hH hqa (add_multiple hr hL hd)
    (add_multiple hs hP hd) hn hpz hlz hsqa.ne_zero hqz hrn hc hrel hcop htr hout

end Residual

theorem rankLE_triple {F P : Polynomial} (hF : Septic F) (hr : middleRank F = 9)
    (hP : P.IsHomogeneous 1) (hp : Prime P) (hq : Apolar F 3 (P * P * P))
    (hgen : ∀ D, Apolar F 3 D → ∃ c : ℂ, D = C c * (P * P * P))
    (hw : ∀ d, Prime d → d ∣ P * P * P → Wide F d) : RankLE F 17 := by
  have hk (D : Polynomial) (hd : Apolar F 3 D) : P ∣ D := by
    obtain ⟨c,rfl⟩ := hgen D hd
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  rcases Triple.bound_or_tangent hF hr hP hp hq hk hw with h | ⟨p,v,S,T,hn,hz,hv,hS,hT,he,ht⟩
  · exact h
  obtain ⟨hs,hnd,hb,U,N,hu,hN,hun,hqa,hsq⟩ :=
    Triple.section_exists hr hP hp hq (hw P hp (dvd_mul_left _ _)) hn hz hv hS hT he ht
  exact Residual.triple_contact_bound hF hP hp hS hnd hgen hn hz hs he hb hu hN hun hqa hsq

end TernarySeptic
end
