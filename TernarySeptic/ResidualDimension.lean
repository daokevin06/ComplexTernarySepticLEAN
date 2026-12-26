import TernarySeptic.Intersection
import TernarySeptic.DoubleSystem
import TernarySeptic.Repeated

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section
namespace TernarySeptic
open MvPolynomial Module

theorem prime_of_line {L : Polynomial} (hL : L.IsHomogeneous 1) (hn : L ≠ 0) : Prime L := by
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  have hd := hL.totalDegree hn
  constructor
  · intro h
    exact one_ne_zero (hd.symm.trans (isUnit_iff_totalDegree_of_isReduced.mp h).2)
  intro U V he
  have hne : U * V ≠ 0 := he ▸ hn
  obtain ⟨hu, hv⟩ := mul_ne_zero_iff.mp hne
  rw [he, totalDegree_mul_of_isDomain hu hv] at hd
  by_contra! h
  have ha := nonunit_degree hu h.1
  have hb := nonunit_degree hv h.2
  omega

namespace Residual

def tests {q R S : Polynomial} (hq : q.IsHomogeneous 4) (hr : R.IsHomogeneous 5)
    (hs : S.IsHomogeneous 5) : Forms 3 × Forms 2 × Forms 2 →ₗ[ℂ] Forms 7 :=
  (toSeventhDegree (by decide : 4 ≤ 7) hq).coprod
    ((toSeventhDegree (by decide : 5 ≤ 7) hr).coprod (toSeventhDegree (by decide : 5 ≤ 7) hs))

/-- The three linear multiples of the degree-six relation account for
the full kernel of the three generators in degree seven. -/
theorem dimension {q R S P L H : Polynomial}
    (hq : q.IsHomogeneous 4) (hr : R.IsHomogeneous 5) (hs : S.IsHomogeneous 5)
    (hP : P.IsHomogeneous 1) (hp : Prime P) (hL : L.IsHomogeneous 1)
    (hpl : ¬P ∣ L) (hn : q ≠ 0) (hc : IsRelPrime q R)
    (he : L * S = P * R - q * H) :
    36 ≤ finrank ℂ (LinearMap.range (tests hq hr hs)) + 17 := by
  let M := tests hq hr hs
  have hker (V : LinearMap.ker M) :
      q * V.val.1.val + (R * V.val.2.1.val + S * V.val.2.2.val) = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp V.property)
  have rel (V : LinearMap.ker M) : L * V.val.2.1.val + P * V.val.2.2.val = 0 := by
    have hdiv : q ∣ R * (L * V.val.2.1.val + P * V.val.2.2.val) := by
      refine ⟨H * V.val.2.2.val - L * V.val.1.val, ?_⟩
      linear_combination L * hker V - V.val.2.2.val * he
    have hd := hc.dvd_of_dvd_mul_left hdiv
    have hh : (L * V.val.2.1.val + P * V.val.2.2.val).IsHomogeneous 3 :=
      (hL.mul (show V.val.2.1.val.IsHomogeneous 2 from V.val.2.1.property)).add
        (hP.mul (show V.val.2.2.val.IsHomogeneous 2 from V.val.2.2.property))
    by_contra h
    obtain ⟨T, ht⟩ := hd
    have ht' : q * T ≠ 0 := ht ▸ h
    have hd' := hh.totalDegree h
    rw [ht, totalDegree_mul_of_isDomain hn (mul_ne_zero_iff.mp ht').2, hq.totalDegree hn] at hd'
    omega
  let J : LinearMap.ker M →ₗ[ℂ] Forms 2 :=
    (LinearMap.fst ℂ (Forms 2) (Forms 2)).comp
      ((LinearMap.snd ℂ (Forms 3) (Forms 2 × Forms 2)).comp (LinearMap.ker M).subtype)
  have hi : Function.Injective J := by
    intro V W h
    have h₁ : V.val.2.1 = W.val.2.1 := h
    have h₂ : V.val.2.2 = W.val.2.2 := by
      have e := rel V
      rw [h₁, ← rel W] at e
      exact Subtype.ext (mul_left_cancel₀ hp.ne_zero (add_left_cancel e))
    have e := hker V
    rw [h₁, h₂, ← hker W] at e
    exact Subtype.ext (Prod.ext (Subtype.ext (mul_left_cancel₀ hn (add_right_cancel e)))
      (Prod.ext h₁ h₂))
  have hle : LinearMap.range J ≤ Double.multiples P 2 := by
    rintro _ ⟨V, rfl⟩
    have hd : P ∣ L * V.val.2.1.val := by
      rw [eq_neg_of_add_eq_zero_left (rel V)]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    exact (hp.dvd_or_dvd hd).resolve_left hpl
  have hk := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hi, Double.dim_multiples hP hp.ne_zero 2 (by decide)] at hk
  have h := M.finrank_range_add_finrank_ker
  rw [finrank_prod, finrank_prod, finrank_forms, finrank_forms] at h
  norm_num [Nat.choose] at h hk
  change 36 ≤ finrank ℂ (LinearMap.range M) + 17
  omega

end Residual
end TernarySeptic
end
