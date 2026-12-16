import P.AbcPolynomialMethod.NullSpaceVanishing.NumberFieldCardCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.Bottom

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem.Over
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2 ConstantTuple.PlaceImpl ConstantTuple.ContainsSpecialLinearNumberField
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

section uniformMordellCountSharpEqRoot
variable {L V : Type} [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → WittVectorSubfieldCarrier p}

variable (p dep N y) in
private def submoduleSubfield_18 (w : ArithmeticProofFramework.PrimePowerModules.submoduleInProof_6 (IhCases L V)) : Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep) :=
  (submoduleDep_8 p dep N y w).map (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype

private theorem submoduleSubfieldIffDep_2 {w : ArithmeticProofFramework.PrimePowerModules.submoduleInProof_6 (IhCases L V)} {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep} :
    Q ∈ submoduleSubfield_18 p dep N y w ↔ DepSubmoduleDepCondition p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

private theorem submoduleSubfieldIdentity_3 (w w' : ArithmeticProofFramework.PrimePowerModules.submoduleInProof_6 (IhCases L V)) :
    submoduleSubfield_18 p dep N y (w ⊓ w') = submoduleSubfield_18 p dep N y w ⊔ submoduleSubfield_18 p dep N y w' :=
  Submodule.map_sup _ _ _

private theorem qMemSubmoduleSubfield {w : ArithmeticProofFramework.PrimePowerModules.submoduleInProof_6 (IhCases L V)} {l : List (ArithmeticProofFramework.PrimePowerModules.submoduleInProof_6 (IhCases L V))}
    {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep} (h : Q ∈ submoduleSubfield_18 p dep N y w) (hl : ∀ x ∈ l, Q ∈ submoduleSubfield_18 p dep N y x) :
    Q ∈ submoduleSubfield_18 p dep N y (.submoduleInProof_45 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := submoduleSubfieldIffDep_2.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := submoduleSubfieldIffDep_2.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact submoduleSubfieldIffDep_2.2 ⟨h1, h2, h3⟩

private theorem qMemSubmoduleSubfield_3 {v : V} {T : Finset L} {θ : ℝ} {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep}
    (h : Q ∈ submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N) (hQ : Q ∈ submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p) (y v) (valuationLtOne_2 T) (θ * N)) :
    Q ∈ submoduleSubfield_18 p dep N y (.atom (.t v T θ)) :=
  submoduleSubfieldIffDep_2.2 ⟨h, hQ⟩
end uniformMordellCountSharpEqRoot

private theorem depEqCoeff_3 {L : Type} {dep : L → ℕ} {p : ℕ} [Fact p.Prime] (y : Pt p L (ResidueGeometry.PrimeFieldClosure p)) (l : L)
    (h : 0 < dep l) : algebraicIndependentEqZero dep (ResidueGeometry.PrimeFieldClosure p) y (X (bottomImpl l h)) = C ((y l).coeff 0) + X (bottomImpl l h) := by
  rw [algebraicIndependentEqZero, ev, aeval_X]
  show ((Pt.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep) y + aevalIdentity p dep (ResidueGeometry.PrimeFieldClosure p) : Pt p L _) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, aevalIdentityEqBottom l h]
  rfl

private theorem coeffIdentity_96 {p : ℕ} [Fact p.Prime] {w : WittVectorSubfieldCarrier p} (hw : WittVector.frobenius w = w) (j : ℕ) :
    w.coeff 0 ^ p ^ j = w.coeff 0 := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ← WittVector.coeff_frobenius_charP, hw]

theorem oneLeCastInl [CardNatAbsCondition] : CardPrimeCondition_3 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N i gg E A DA _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < subgroupInProof_11 ι κ Unit (m + 1) s (.inl (pl i)) := Nat.succ_pos m
  have h0 : 0 < subgroupInProof_11 ι κ Unit (m + 1) s (.inr (.inr (.inl (i, ())))) := Nat.one_pos
  have toFunFinsupp : supIdentity (κ := κ) (φ := Unit) (s := s) p (m + 1) (grpOver p _ _ (X (pl i))) = X (bottomImpl _ hm0) ^ p ^ m := by
    rw [grpOver, aeval_X, map_pow, aevalIdentityEqBottom (pl i) (Nat.succ_pos m), Nat.add_sub_cancel]
    exact congrArg (· ^ p ^ m) (rename_X _ _)
  rw [toFunFinsupp]
  have logDetGt := fun ω j => depMembership_13 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ω := ω) hm0 rfl j
  have hDepMembershipIdentity := fun ω j => depMembership_13 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at hDepMembershipIdentity
  have hBottomEqBy : (X (bottomImpl _ h0) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit (m + 1) s)) ∈ submoduleDep p _ _ 1 k := by
    have := SigDepTheory.qMemSubmoduleDep (hDepMembershipIdentity 1 1)
    rw [pow_one] at this
    exact depBound_3 (by simpa using hk) this
  have hBottomEqBy_2 : (X (bottomImpl _ hm0) ^ p ^ m : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit (m + 1) s)) ∈ submoduleDep p _ _ 1 k := by
    have := SigDepTheory.qMemSubmoduleDep (logDetGt 1 1)
    rw [pow_one] at this
    exact depBound_3 (by simpa using hk) this
  have iU : ∀ g : ι → Fin (traceEnd ι (m + 1) s k + 1), algebraicIndependentEqZero (subgroupInProof_11 ι κ Unit (m + 1) s) (ResidueGeometry.PrimeFieldClosure p)
      (valuesInProof (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
      (X (bottomImpl _ hm0) ^ p ^ m - X (bottomImpl _ h0)) ∈ submoduleDep_3 p _ _ (valuationLtOne_2 (subgroupInProof_10 κ i)) 1 := fun g => by
    have subringInProof_57 : valuesInProof (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inl (pl i)) =
        ((g (pl i) : ℕ) : WittVectorSubfieldCarrier p) := by
      show (⇑WittVector.frobenius)^[m + 1 - (m + 1)] _ = _
      rw [Nat.sub_self]
      rfl
    have submoduleZMod_12 : valuesInProof (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inl (i, ())))) =
        ((g (pl i) : ℕ) : WittVectorSubfieldCarrier p) :=
      Function.iterate_fixed (map_natCast _ _) _
    have hw : WittVector.frobenius ((g (pl i) : ℕ) : WittVectorSubfieldCarrier p) = ((g (pl i) : ℕ) : WittVectorSubfieldCarrier p) := map_natCast _ _
    rw [map_sub, map_pow, depEqCoeff_3, depEqCoeff_3, subringInProof_57, submoduleZMod_12, add_pow_char_pow, ← map_pow, coeffIdentity_96 hw,
      add_sub_add_left_eq_sub]
    have h1 := SigDepTheory.qMemSubmoduleDep_5 (logDetGt (valuationLtOne_2 (subgroupInProof_10 κ i)) 1)
    have h2 := SigDepTheory.qMemSubmoduleDep_5 (hDepMembershipIdentity (valuationLtOne_2 (subgroupInProof_10 κ i)) 1)
    rw [pow_one, Nat.cast_one, one_mul, valuationLtOne_2, ite_eq_left (by simp [subgroupInProof_10])] at h1 h2
    exact Submodule.sub_mem _ h1 h2
  have y0Impl : valuesInProof (s := s) (k := k) (m + 1) z ρ pl (.inl ()) = 0 :=
    funext fun _ => Function.iterate_fixed (map_zero _) _
  generalize (X (bottomImpl _ hm0) ^ p ^ m : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit (m + 1) s)) = U at hBottomEqBy_2 iU ⊢
  generalize (X (bottomImpl _ h0) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit (m + 1) s)) = π at hDepMembershipIdentity hBottomEqBy iU ⊢
  refine submoduleSubfieldIffDep_2.1 ?_
  have toFunFinsupp : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [submoduleSubfieldIdentity_3, toFunFinsupp, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hOT : π ^ j * (U - π) ^ (E - j) * A ∈ submoduleDep_5 p (subgroupInProof_11 ι κ Unit (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) N :=
    SigDepTheory.qMemSubmoduleDep_3 (mulMemDep (mulMemDep (powMemDep hBottomEqBy j) (powMemDep (Submodule.sub_mem _ hBottomEqBy_2 hBottomEqBy) _)) hA) (by
      rw [Nat.cast_sub hjE]
      linarith)
  by_cases hj' : (gg + intermediateFieldInProof_2 k s) * N < j
  · refine Submodule.mem_sup_right (qMemSubmoduleSubfield_3 hOT ?_)
    rw [y0Impl, depIdentity_9, mul_assoc]
    refine SigDepTheory.mulMemSubmoduleDep (SigDepTheory.valueNonneg_21 _)
      (SigDepTheory.qMemSubmoduleDep_2 (SigDepTheory.qMemSubmoduleDep_5 (hDepMembershipIdentity _ j)) ?_) _
    rwa [valuationLtOne_2, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  · have normLePow : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ submoduleSubfield_18 p _ N (valuesInProof (s := s) (k := k) (m + 1) z ρ pl)
        (.atom (.t (.inr (.inr (i, g))) (subgroupInProof_10 κ i) (2 * intermediateFieldInProof_2 k s))) := fun g =>
      qMemSubmoduleSubfield_3 hOT (powMemSubmoduleDep (SigDepTheory.valueNonneg_21 _) (iU g) (by
        rw [Nat.cast_sub hjE]
        linarith) _ _)
    refine Submodule.mem_sup_left (qMemSubmoduleSubfield (normLePow _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact normLePow _

end Arithmetic.ConstantTuple.RuleSystem.Over
