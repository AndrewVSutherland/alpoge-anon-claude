import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

theorem schemeSettingEqPow {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (m : ℕ)
    (a f : K) (τ : Fin p → K) :
    aevalNeIdeal m (a • V.SchemeSetting.wedgeD L p τ) f = existsSubalgebraAlgebraicIndependent L m τ (f * a ^ m) := by
  have h := (PiTensorProduct.tprod K :
    MultilinearMap K (fun _ : Fin m => ⋀[K]^p Ω[K⁄L]) _).map_smul_univ
    (fun _ => a) (fun _ => V.SchemeSetting.wedgeD L p τ)
  beta_reduce at h
  simp only [aevalNeIdeal, existsSubalgebraAlgebraicIndependent]
  rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul]

theorem centreCharZero : ModelConditionCondition_42 := by
  intro centre implicitInProof integralExistsLift_3 smoothHypersurfacesExplicitBounds implicitInProof_3 L K _ _ _ _ X Δ n hΔ
  have : CharZero L := (algebraMap L ℂ).charZero
  rw [(integralExistsLift_3 L K X Δ n hΔ).1]
  apply not_congr
  constructor
  · rintro ⟨p, m, τ, f, hp, hind, hTendstoEqBy⟩
    exact ⟨p, m, V.SchemeSetting.wedgeD L p τ, f, hp, hind, hTendstoEqBy⟩
  · rintro ⟨p, m, ω, f, hp, hind, hTendstoEqBy⟩
    have differentiableOnEqExp : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
        PiTensorProductTprodCondition O (aevalNeIdeal m ω (f i)) := by
      intro i O hO
      obtain ⟨b, q, hq, hsub⟩ := centre L K X O hO
      obtain ⟨z, ι, sumBound, hT⟩ := hTendstoEqBy i b q hq
      exact (implicitInProof_3 L K p m O _).2 X Δ hO
        (implicitInProof L K X Δ n p m b q z ι _ O hΔ.2.2.1 sumBound hT hsub)
    obtain ⟨a, ha⟩ := smoothHypersurfacesExplicitBounds L K p m ω f ⟨X⟩ hind differentiableOnEqExp
    have key : ∀ i, aevalNeIdeal m ω (f i) = existsSubalgebraAlgebraicIndependent L m (fun j : Fin p => f j.succ / f 0) (f i * a ^ m) :=
      fun i => by rw [ha]; exact schemeSettingEqPow m a (f i) _
    have hfunImpl : (fun i => existsSubalgebraAlgebraicIndependent L m (fun j : Fin p => f j.succ / f 0) (f i * a ^ m)) =
        fun i => aevalNeIdeal m ω (f i) := funext fun i => (key i).symm
    refine ⟨p, m, fun j : Fin p => f j.succ / f 0, fun i => f i * a ^ m, hp, ?_, ?_⟩
    · rw [hfunImpl]
      exact hind
    · intro i b q hq
      obtain ⟨z, ι, sumBound, hT⟩ := hTendstoEqBy i b q hq
      exact ⟨z, ι, sumBound, key i ▸ hT⟩

end Arithmetic.RegularForms
