import TernarySeptic.Reduction

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic
open MvPolynomial

/-- Two evaluations agreeing up to scale on the apolar quartics give a
difference which lifts through the third catalecticant. -/
theorem chord_lift {F : Polynomial} {p q : Fin 3 → ℂ} {u v : ℂ}
    (h : ∀ D : Polynomial, Apolar F 4 D → u * eval p D = v * eval q D) :
    ∃ R : Polynomial, R.IsHomogeneous 3 ∧ ∀ D : Polynomial, D.IsHomogeneous 4 →
      pairing F (R * D) = u * eval p D - v * eval q D := by
  let L := u • pointEval 4 p - v • pointEval 4 q
  have hm : L ∈ LinearMap.range (contraction (pairing F) 3 4) := by
    rw [contraction_range, Submodule.mem_dualAnnihilator]
    intro D hD
    change u * eval p D.val - v * eval q D.val = 0
    apply sub_eq_zero.mpr
    apply h D.val
    refine ⟨D.property, ?_⟩
    intro E hE
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hD) (⟨E,hE⟩ : Forms 3)
  obtain ⟨R, he⟩ := hm
  exact ⟨R.val, R.property, fun D hD => LinearMap.congr_fun he (⟨D,hD⟩ : Forms 4)⟩

def chordResidual (F R : Polynomial) (p q : Fin 3 → ℂ) (u v : ℂ) : Polynomial :=
  F - C (u / eval p R) * linearForm p ^ 7 - C (-v / eval q R) * linearForm q ^ 7

theorem chord_septic {F : Polynomial} (hF : Septic F)
    (R : Polynomial) (p q : Fin 3 → ℂ) (u v : ℂ) :
    Septic (chordResidual F R p q u v) :=
  IsHomogeneous.sub (IsHomogeneous.sub hF (IsHomogeneous.C_mul (seventh_power_septic p) _))
    (IsHomogeneous.C_mul (seventh_power_septic q) _)

/-- When both evaluations on the old cubics vanish, the pencil gains
exactly the one class represented by the lift. -/
theorem chord_kernel {F R P : Polynomial} {p q : Fin 3 → ℂ} {u v : ℂ}
    (hP : Apolar F 4 P) (hy : eval p P ≠ 0)
    (hu : u ≠ 0) (he : u * eval p P = v * eval q P)
    (hvan : ∀ D : Polynomial, Apolar F 3 D → eval p D = 0 ∧ eval q D = 0)
    (hR : R.IsHomogeneous 3) (hp : eval p R ≠ 0) (hq : eval q R ≠ 0)
    (hlift : ∀ D : Polynomial, D.IsHomogeneous 4 →
      pairing F (R * D) = u * eval p D - v * eval q D)
    (D : Polynomial) :
    Apolar (chordResidual F R p q u v) 3 D ↔
      ∃ t : ℂ, Apolar F 3 (D - C t * R) := by
  let G := chordResidual F R p q u v
  have hRG : Apolar G 3 R := two_power_cubic hR hp hq hlift
  constructor
  · intro hD
    let t := eval p D / eval p R
    have hd (A : Polynomial) (ha : A.IsHomogeneous 4) :
        pairing F (D * A) =
          u * t * eval p A - v * (eval q D / eval q R) * eval q A := by
      have e := hD.2 A ha
      have hda : (D * A).IsHomogeneous 7 := hD.1.mul ha
      unfold chordResidual at e
      rw [pairing_remove _ q _ hda, pairing_remove _ p _ hda, map_mul (eval p),
        map_mul (eval q)] at e
      unfold t
      simp only [div_eq_mul_inv] at e ⊢
      linear_combination e
    have hrel : t = eval q D / eval q R := by
      have e := hd P hP.1
      rw [mul_comm D P, hP.2 D hD.1] at e
      apply mul_left_cancel₀ (mul_ne_zero hu hy)
      calc
        _ = (v * eval q P) * (eval q D / eval q R) := by linear_combination -e
        _ = _ := by rw [he]
    refine ⟨t, hD.1.sub (hR.C_mul t), ?_⟩
    intro A ha
    rw [sub_mul, mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_sub, map_smul,
      smul_eq_mul, hd A ha, hlift A ha, ← hrel]
    ring
  · rintro ⟨t, h⟩
    obtain ⟨h₁,h₂⟩ := hvan _ h
    have h' : Apolar G 3 (D - C t * R) :=
      (h.remove (by decide) h₁ _).remove (by decide) h₂ _
    rw [← sub_add_cancel D (C t * R)]
    refine ⟨h'.1.add (hR.C_mul t), ?_⟩
    intro A ha
    change pairing G _ = 0
    rw [add_mul, map_add, h'.2 A ha, mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_smul,
      hRG.2 A ha, smul_zero, add_zero]

end TernarySeptic
end
