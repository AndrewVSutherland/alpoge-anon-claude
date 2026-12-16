import P.NumberFieldHouses.SlopeTwoReduction.PrimeMvPolynomialCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace UnivSupCondition_2

theorem depBound (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {γ γ' : ℝ}
    (h : γ ≤ γ') : submoduleDep p dep K ω γ ≤ submoduleDep p dep K ω γ' :=
  restrictSupport_mono (R := K) fun _ ha => le_trans ha h

end UnivSupCondition_2

theorem subfieldInl (h₁ : PrimeCondition_18) (h₂ : PrimeSubmoduleDepCondition_2) (h₃ : PrimeWittVectorCondition_16) (h₄ : PrimeSubfieldCondition_18)
    (h₅ : PrimeCondition_12) (h₆ : PrimeGrpOverCondition) (h₇ : PrimeMvPolynomialCondition_11) : PrimeMvPolynomialCondition_20 := by
  intro p _ ι κ n s k k' z ρ u g τ γ U V m hn hk hm hg H G hG
  set ψ := renameElimInr (ResidueGeometry.PrimeFieldClosure p) n (Sum.inl : ι → ArithmeticAllDegreesFormCarrier_2 ι s) with hψ
  have hkkImpl : k ≤ k' := by omega
  have hd : (submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 k).map ψ.toLinearMap ≤
      submoduleDep p (fun _ : ArithmeticAllDegreesFormCarrier_2 ι s => n) (ResidueGeometry.PrimeFieldClosure p) 1 k := by
    have := (h₂ p (ResidueGeometry.PrimeFieldClosure p) ι (ArithmeticAllDegreesFormCarrier_2 ι s) n Sum.inl 1 1 1 k zero_le_one (fun _ => by simp)).1
    simpa using this
  have hd' : (submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 k).map ψ.toLinearMap ≤
      submoduleDep p (fun _ : ArithmeticAllDegreesFormCarrier_2 ι s => n) (ResidueGeometry.PrimeFieldClosure p) 1 k' :=
    hd.trans (UnivSupCondition_2.depBound p _ _ _ (by exact_mod_cast hkkImpl))
  have hr : ∀ i, (fun i => eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ArithmeticAllDegreesFormCarrier_2 ι s => n) (ResidueGeometry.PrimeFieldClosure p))
      (mvPolynomialInProof_129 ρ u m i)) (Sum.inl i) = WittVector.map ψ.toRingHom
        (eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ i)) := fun i =>
    h₇ p ι (ArithmeticAllDegreesFormCarrier_2 ι s) n Sum.inl (ρ i)
  have h0 := h₃ p (ResidueGeometry.PrimeFieldClosure p) ι (ArithmeticAllDegreesFormCarrier_2 ι s) κ (ArithmeticAllDegreesFormCarrier_3 κ s) n k k' Sum.inl Sum.inl
    (fun i => eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ i))
    (fun i => eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ArithmeticAllDegreesFormCarrier_2 ι s => n) (ResidueGeometry.PrimeFieldClosure p)) (mvPolynomialInProof_129 ρ u m i))
    hkkImpl hr
  have hmapImpl := h₁ p (ResidueGeometry.PrimeFieldClosure p) ι (ArithmeticAllDegreesFormCarrier_2 ι s) κ (ArithmeticAllDegreesFormCarrier_3 κ s) Unit n k k' s ψ _ _ τ (elimInProof_28 τ) γ
    (fun j => γ j / 2) (fun j _ => grpOver p _ _ (X (u j)) ^ g j)
    (fun j _ => grpOver p _ _ (X (inrInl_11 u s j)) ^ g j) hd' ?_ h0 ?_
  · have hG' : ψ G ∈ submoduleSubfield_6 p n k' (mvPolynomialInProof_129 ρ u m) (inrInl_11 u s) g (elimInProof_28 τ) (fun j => γ j / 2) s :=
      hmapImpl (Submodule.mem_map_of_mem hG)
    have := H (ψ G) hG'
    rw [hψ, h₅] at this
    exact this
  · intro j _
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hd') (inf_le_right.trans ?_))
    have := (h₂ p (ResidueGeometry.PrimeFieldClosure p) ι (ArithmeticAllDegreesFormCarrier_2 ι s) n Sum.inl τ (elimInProof_28 τ) (1 / 2) (γ j) (by norm_num)
      (fun l => by simp [elimInProof_28]; ring)).1
    convert this using 2
    ring
  · intro j hj _
    have hU : ψ (grpOver p _ _ (X (u j)) ^ g j) = grpOver p (fun _ : ArithmeticAllDegreesFormCarrier_2 ι s => n) (ResidueGeometry.PrimeFieldClosure p)
        (X (Sum.inl (u j))) ^ g j := by
      rw [map_pow, hψ, h₆]
    rw [hU]
    refine (mul_le_mul' le_rfl hd).trans ?_
    have hb : inrInl_11 u s j = Sum.inr (Sum.inl ⟨j, hj⟩) := by simp [inrInl_11, hj]
    rw [hb]
    refine h₄ p (ArithmeticAllDegreesFormCarrier_2 ι s) (ArithmeticAllDegreesFormCarrier_3 κ s) n k k' (g j) _ (Sum.inr ⟨j, hj⟩) (m ⟨j, hj⟩) (Sum.inl (u j))
      (Sum.inr (Sum.inl ⟨j, hj⟩)) (Sum.inr (Sum.inr ⟨j, hj⟩)) hn (hm _) (hg j hj) hk ?_
    simp [mvPolynomialInProof_129]

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
