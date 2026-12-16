module

public import P.ResidueGeometry.AdaptedBases.PrimeZModWittVectorStabData
import P.CellFunctionalCalculus.SlopeMaximisers.CoeffMemMvPowerSeries

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {K : Type} [Field K] {M M' : FiniteMassSubmoduleSystem.{0} K} {p n : ℕ} (L : ZMod (p ^ n) → MatrixZModCondition M) (D : ℕ)

def torZMod (w : ZMod (p ^ n)) : (mvPolynomialMatrix M)ˣ := (L (w * 2⁻¹)).tor p D (-1) * (L 0).tor p D (-1)
open Classical in
def torUnits (w : ZMod (p ^ n)) (τ : K) : (mvPolynomialMatrix M)ˣ :=
  if h : τ = 0 then 1
  else ((L 0).tor p D (Units.mk0 τ h))⁻¹ * torZMod L D w * (L 0).tor p D (Units.mk0 τ h)
def ofFnTorUnits (ξ : WittVector p K) : (mvPolynomialMatrix M)ˣ :=
  (List.ofFn fun j : Fin n =>
    torUnits L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (ξ.coeff j ^ p ^ (n - 1 - j))).prod

theorem torUnitsEqOne (w : ZMod (p ^ n)) : torUnits L D w 0 = 1 := by simp [torUnits]

theorem unitsEqTorUnits {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) (w : ZMod (p ^ n)) (τ : K) :
    Units.map (appIdentitySub Φ).toMonoidHom (torUnits L D w τ) = torUnits (fun z => (L z).map h) D w τ := by
  simp only [torUnits, torZMod]
  split_ifs <;> simp only [map_mul, map_inv, map_one, MatrixZModCondition.unitsEqTor _ h]

private def subalgebraInProof_144 : Subalgebra K (mvPolynomialMatrix M) where
  carrier := {x | (∀ φ, (∀ z, (L z).CommuteIsHomogeneousCondition φ) → Commute φ x) ∧ ∀ T, (∀ z, (L z).MeasurableSetCellCondition T) → Stab x T}
  mul_mem' hx hy :=
    ⟨fun φ h => (hx.1 φ h).mul_right (hy.1 φ h), fun T h => (hx.2 T h).mul (hy.2 T h)⟩
  add_mem' hx hy :=
    ⟨fun φ h => (hx.1 φ h).add_right (hy.1 φ h), fun T h => (hx.2 T h).add (hy.2 T h)⟩
  algebraMap_mem' a := ⟨fun φ _ => Algebra.commute_algebraMap_right a φ, fun T _ => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.ackMembership T).smul a⟩

private theorem subalgebraMembership_6 (z : ZMod (p ^ n)) (f : ℝ → K) : (L z).instMulIdentityCard f ∈ subalgebraInProof_144 L :=
  ⟨fun φ h => (h z f).symm, fun T h => MatrixZModCondition.stabInProof (h z) f⟩

private theorem xMemSubalgebra {G : SubalgebraEndIdemSupportIdentityData_2 M} (hπ : ∀ a, G.π a ∈ subalgebraInProof_144 L) (x : mvPolynomialMatrix M)
    (h : ∀ a b, G.π a * x * G.π b ∈ subalgebraInProof_144 L) : x ∈ subalgebraInProof_144 L := by
  refine ⟨fun φ hφ => IdemStabTheory.fEqG_3 G fun a b => ?_,
    fun T hT => G.stabInProof_6 fun a b => (h a b).2 T hT⟩
  have ha := ((hπ a).1 φ hφ).eq
  have hb := ((hπ b).1 φ hφ).eq
  calc G.π a * (φ * x) * G.π b = φ * (G.π a * x * G.π b) := by
        rw [← mul_assoc, ← ha]; simp only [mul_assoc]
    _ = G.π a * x * G.π b * φ := ((h a b).1 φ hφ).eq
    _ = G.π a * (x * φ) * G.π b := by rw [mul_assoc _ _ φ, ← hb]; simp only [mul_assoc]

variable [Fact p.Prime]

private theorem zModIdentity_125 (hL : ∀ z, (L z).totalDegreeIffEval = (L 0).totalDegreeIffEval) :
    ∃ G : SubalgebraEndIdemSupportIdentityData_2 M, (∀ i, G.π i = (L 0).degreeOfEqMinpoly p D i) ∧ ∀ (w : ZMod (p ^ n)) (j : Fin n),
      (∃ c, CoeffZeroOneCoeffMemTheory.subringInProof_51 G (subalgebraInProof_144 L) (fun τ => (torUnits L D w (τ j)).1) c) ∧
      ∃ c, CoeffZeroOneCoeffMemTheory.subringInProof_51 G (subalgebraInProof_144 L) (fun τ => (torUnits L D w (τ j))⁻¹.1) c := by
  obtain ⟨G, hπ, hfnImpl, -, hlt⟩ := (L 0).existsStepStab (Fact.out : p.Prime).ne_zero D
  have hA a : G.π a ∈ subalgebraInProof_144 L := hπ a ▸ subalgebraMembership_6 L 0 _
  have tor (t : Kˣ) : ((L 0).tor p D t).1 = G.instMulIdentityCard fun i => (t : K) ^ i := (hfnImpl _).symm
  have powerSeriesEqTeichmuller (v : (mvPolynomialMatrix M)ˣ) (g : K → (mvPolynomialMatrix M)ˣ) (g0Impl : g 0 = 1)
      (gt : ∀ t (ht : t ≠ 0),
        g t = ((L 0).tor p D (Units.mk0 t ht))⁻¹ * v * (L 0).tor p D (Units.mk0 t ht))
      (hvImpl : v.1 ∈ subalgebraInProof_144 L) (up : ∀ a b, b < a → G.π a * v.1 * G.π b = 0)
      (diag : ∀ a, G.π a * v.1 * G.π a = G.π a) (j : Fin n) :
      ∃ c, CoeffZeroOneCoeffMemTheory.subringInProof_51 G (subalgebraInProof_144 L) (fun τ => (g (τ j)).1) c :=
    CoeffZeroOneCoeffMemTheory.existsSubring_6 (f := fun t => (g t).1) (xMemSubalgebra L hA) hA hvImpl up diag
      (fun t a b => by
      by_cases ht : t = 0
      · subst ht
        rw [g0Impl, Units.val_one]
        exact CoeffZeroOneCoeffMemTheory.mulEqToNat up diag a b
      · rw [gt t ht, Units.val_mul, Units.val_mul, ← map_inv, tor, tor]
        simpa using CoeffZeroOneCoeffMemTheory.powEqToNat up ht a b) j
  refine ⟨G, hπ, fun w j => ?_⟩
  obtain ⟨G', -, starNegNegDotProductEq, -, hlt'⟩ := (L (w * 2⁻¹)).existsStepStab (Fact.out : p.Prime).ne_zero D
  have hh i : G'.valuationStrictBound_2 i = G.valuationStrictBound_2 i := by rw [hlt, hlt', hL]
  let s : ℤ → K := fun i => (-1) ^ i
  have ssImpl a : s a * s a = 1 := by simp [s, ← mul_zpow]
  have e : (torZMod L D w).1 = G'.instMulIdentityCard s * G.instMulIdentityCard s := by rw [torZMod, Units.val_mul, tor, MatrixZModCondition.torEqPow, starNegNegDotProductEq]; rfl
  have e' : (torZMod L D w)⁻¹.1 = G.instMulIdentityCard s * G'.instMulIdentityCard s := by
    rw [torZMod, mul_inv_rev, ← map_inv, ← map_inv, inv_neg_one, Units.val_mul, tor, MatrixZModCondition.torEqPow, starNegNegDotProductEq]
    rfl
  have m1 : G.instMulIdentityCard s ∈ subalgebraInProof_144 L := hfnImpl s ▸ subalgebraMembership_6 L 0 _
  have prodEqMul : G'.instMulIdentityCard s ∈ subalgebraInProof_144 L := starNegNegDotProductEq s ▸ subalgebraMembership_6 L _ _
  have detEqFromCols a b : G.π a * (G'.instMulIdentityCard s * G.instMulIdentityCard s) * G.π b = s b • (G.π a * G'.instMulIdentityCard s * G.π b) := by
    rw [← mul_assoc, mul_assoc _ (G.instMulIdentityCard s), G.mulIdentity_39, mul_smul_comm]
  have evalEqAlgebraMap_5 a b : G.π a * (G.instMulIdentityCard s * G'.instMulIdentityCard s) * G.π b = s a • (G.π a * G'.instMulIdentityCard s * G.π b) := by
    rw [← mul_assoc, G.mulIdentity_78, smul_mul_assoc, smul_mul_assoc]
  have d a : s a • (G.π a * G'.instMulIdentityCard s * G.π a) = G.π a := by
    rw [CoeffZeroOneCoeffMemTheory.mulIdentity_325 hh, smul_smul, ssImpl, one_smul]
  exact ⟨powerSeriesEqTeichmuller _ _ (torUnitsEqOne L D w) (fun t ht => by simp [torUnits, ht]) (e ▸ mul_mem prodEqMul m1)
      (fun a b hab => by rw [e, detEqFromCols, CoeffZeroOneCoeffMemTheory.mulEqZero_19 hh s hab, _root_.smul_zero])
      (fun a => by rw [e, detEqFromCols, d]) j,
    powerSeriesEqTeichmuller _ (fun t => (torUnits L D w t)⁻¹) (by simp [torUnitsEqOne]) (fun t ht => by simp [torUnits, ht, mul_assoc])
      (e' ▸ mul_mem m1 prodEqMul)
      (fun a b hab => by rw [e', evalEqAlgebraMap_5, CoeffZeroOneCoeffMemTheory.mulEqZero_19 hh s hab, _root_.smul_zero])
      (fun a => by rw [e', evalEqAlgebraMap_5, d]) j⟩

omit [Fact p.Prime] in
private theorem mvPowerSeriesGt {N : MatrixZModCondition M} {G : SubalgebraEndIdemSupportIdentityData_2 M} (π : ∀ i, G.π i = N.degreeOfEqMinpoly p D i)
    {A : Subalgebra K (mvPolynomialMatrix M)}
    {F : (Fin n → K) → mvPolynomialMatrix M} {c : MvPowerSeries (Fin n) (mvPolynomialMatrix M)} (h : CoeffZeroOneCoeffMemTheory.subringInProof_51 G A F c)
    {f : WittVector p K → mvPolynomialMatrix M} (hf : ∀ ξ, f ξ = F fun j => ξ.coeff j ^ p ^ (n - 1 - j)) :
    IsLocalRingIdealCondition N D f fun I => MvPowerSeries.coeff I c :=
  ⟨h.zero, fun I a => by simpa [π] using h.deg I a,
    fun ξ a b hab => by rw [hf, ← π, ← π]; exact h.up _ a b hab,
    fun ξ a k => by
      rw [hf, ← π, ← π, h.poly, CoeffZeroOneCoeffMemTheory.hom, Finset.sum_mul]
      simp only [smul_mul_assoc, coeffInProof_9]⟩

theorem oneIdentity_35 : ofFnTorUnits L D 0 = 1 := List.prod_eq_one fun x hx => by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  rw [WittVector.zero_coeff, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), torUnitsEqOne]
set_option linter.unusedSectionVars false in
theorem ofFnProdEq {ξ finiteIndexInProof : WittVector p K} (h : ∀ j < n, ξ.coeff j = finiteIndexInProof.coeff j) :
    ofFnTorUnits L D ξ = ofFnTorUnits L D finiteIndexInProof := by
  simp only [ofFnTorUnits, fun j : Fin n => h j j.2]
set_option linter.unusedSectionVars false in
theorem unitsIdentity {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) (ξ : WittVector p K) :
    Units.map (appIdentitySub Φ).toMonoidHom (ofFnTorUnits L D ξ) = ofFnTorUnits (fun z => (L z).map h) D ξ := by
  simp only [ofFnTorUnits, map_list_prod, List.map_ofFn, Function.comp_def, unitsEqTorUnits L D h]
theorem existsCommuteStab (hL : ∀ z, (L z).totalDegreeIffEval = (L 0).totalDegreeIffEval) : ∃ co optionEquivLeftCoeff : (Fin n →₀ ℕ) → mvPolynomialMatrix M,
    IsLocalRingIdealCondition (L 0) D (fun ξ => (ofFnTorUnits L D ξ).1) co ∧ IsLocalRingIdealCondition (L 0) D (fun ξ => (ofFnTorUnits L D ξ)⁻¹.1) optionEquivLeftCoeff ∧
    (∀ φ, (∀ z, (L z).CommuteIsHomogeneousCondition φ) →
      (∀ ξ, Commute φ (ofFnTorUnits L D ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (optionEquivLeftCoeff I)) ∧
    ∀ T, (∀ z, (L z).MeasurableSetCellCondition T) →
      (∀ ξ, Stab (ofFnTorUnits L D ξ).1 T ∧ Stab (ofFnTorUnits L D ξ)⁻¹.1 T) ∧
        ∀ I, Stab (co I) T ∧ Stab (optionEquivLeftCoeff I) T := by
  obtain ⟨G, hπ, matInProof_7⟩ := zModIdentity_125 L D hL
  have val (l : List (mvPolynomialMatrix M)ˣ) : (l.prod : mvPolynomialMatrix M) = (l.map (↑)).prod :=
    map_list_prod (Units.coeHom _) l
  obtain ⟨c, hc⟩ : ∃ c, CoeffZeroOneCoeffMemTheory.subringInProof_51 G (subalgebraInProof_144 L)
      (fun τ => (List.ofFn fun j : Fin n =>
        torUnits L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).prod.1) c := by
    convert CoeffZeroOneCoeffMemTheory.existsSubringProd (List.ofFn fun j : Fin n => fun τ : Fin n → K =>
      (torUnits L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).1) fun f hf => ?_ using 3
    · funext τ
      rw [val, Pi.list_prod_apply, List.map_ofFn, List.map_ofFn]
      rfl
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
      exact (matInProof_7 _ j).1
  obtain ⟨c', hc'⟩ : ∃ c, CoeffZeroOneCoeffMemTheory.subringInProof_51 G (subalgebraInProof_144 L)
      (fun τ => (List.ofFn fun j : Fin n =>
        torUnits L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).prod⁻¹.1) c := by
    convert CoeffZeroOneCoeffMemTheory.existsSubringProd (List.ofFn fun j : Fin n => fun τ : Fin n → K =>
      (torUnits L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j))⁻¹.1).reverse fun f hf => ?_ using 3
    · funext τ
      simp only [List.prod_inv_reverse, val, Pi.list_prod_apply, List.map_reverse, List.map_ofFn]
      rfl
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
      exact (matInProof_7 _ j).2
  exact ⟨_, _, mvPowerSeriesGt D hπ hc fun _ => rfl, mvPowerSeriesGt D hπ hc' fun _ => rfl, fun φ hφ =>
    ⟨fun ξ => (hc.mem _).1 φ hφ, fun I => ⟨(hc.coeff_mem I).1 φ hφ, (hc'.coeff_mem I).1 φ hφ⟩⟩,
    fun T hT => ⟨fun ξ => ⟨(hc.mem _).2 T hT, (hc'.mem _).2 T hT⟩,
      fun I => ⟨(hc.coeff_mem I).2 T hT, (hc'.coeff_mem I).2 T hT⟩⟩⟩

end ArithmeticProofFramework.PrimePowerModules
