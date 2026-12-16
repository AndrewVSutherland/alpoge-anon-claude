import P.ResidueGeometry.WittLinearExtensions.LamGamCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure ResidueGaussianGeometry)

namespace PrimeNeZeroCondition_64

theorem hcFilterUpwardsGt {p : ℕ} {L : Type} [CompleteRankLattice L] {e f : ℕ → subgroupInProof_17 L} {x : ℕ → L2Filtration L} {y z : L2Filtration L}
    (h : AtTopCondition_2 p (fun D => e D • x D) y) (h' : AtTopCondition_2 p (fun D => f D • y) z) :
    AtTopCondition_2 p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'

variable {p : ℕ} [Fact p.Prime]

theorem wittVectorIdentity_42 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : PrimeFieldClosure p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : PrimeFieldClosure p) * WittVector.teichmuller p (-1 : PrimeFieldClosure p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : WittVectorSubfieldCarrier p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : PrimeFieldClosure p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (PrimeFieldClosure p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)

theorem adjoinRootIdentity_3 (D : ℕ) : adjoinRoot D (-1 : (PrimeFieldClosure p)ˣ) = -1 :=
  Units.ext (by simp [adjoinRoot])

variable {W : ResidueGaussianGeometry p} {n : ℕ}

theorem torUnitsEqTor (L : ZMod (p ^ n) → MatrixZModCondition W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (PrimeFieldClosure p)ˣ) :
    subgroupSub (torUnits L D w (subfieldInProof_7 D (u : PrimeFieldClosure p))) =
      subgroupSub ((L 0).tor p D (adjoinRoot D u⁻¹)) * subgroupSub ((L (w * 2⁻¹)).tor p D (adjoinRoot D (-1))) *
        subgroupSub ((L 0).tor p D (adjoinRoot D (-1))) * subgroupSub ((L 0).tor p D (adjoinRoot D u)) := by
  have h : subfieldInProof_7 D (u : PrimeFieldClosure p) ≠ 0 := (adjoinRoot D u).ne_zero
  have hu : Units.mk0 (subfieldInProof_7 D (u : PrimeFieldClosure p)) h = adjoinRoot D u := Units.ext rfl
  have hi : adjoinRoot D u⁻¹ = (adjoinRoot D u)⁻¹ := map_inv (Units.map _) u
  unfold torUnits
  simp only [h, ↓reduceDIte]
  rw [hu, torZMod, hi, adjoinRootIdentity_3]
  simp only [map_mul, map_inv, mul_assoc]

end PrimeNeZeroCondition_64

open PrimeNeZeroCondition_64 in
theorem hruleOfForall : PrimeNeZeroCondition_64 := by
  intro p _ _ W n ζ ξ V L hp hrule hU hT w t y a
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : subfieldInProof_7 D (0 : PrimeFieldClosure p) = 0 := map_zero _
    beta_reduce
    simp only [root, torUnitsEqOne, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul, add_zero]
    exact CondSuccCondition.reflImpl _ le_rfl
  · set u := Units.mk0 t ht
    have step := hcFilterUpwardsGt (hcFilterUpwardsGt (hcFilterUpwardsGt (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : PrimeFieldClosure p) from rfl, torUnitsEqTor, mul_smul, mul_smul, mul_smul]
    · have hframe : OrthonormalCondition (matrixFinrank (y + WittVector.teichmuller p t * (w.val : WittVectorSubfieldCarrier p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [matrixFinrank] at h1
      refine hrule.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [matrixFinrank]
      · simp only [matrixFinrank, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero, zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one, wittVectorIdentity_42 hp]
        rw [show (u : PrimeFieldClosure p) = t from rfl]
        have hTT : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : WittVectorSubfieldCarrier p) ^ n ∣ (w.val : WittVectorSubfieldCarrier p) - 2 * ((w * 2⁻¹).val : WittVectorSubfieldCarrier p) := by
          have hcop : Nat.Coprime 2 (p ^ n) :=
            ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (WittVectorSubfieldCarrier p)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * hTT

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
