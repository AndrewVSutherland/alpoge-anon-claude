module
public import P.ThetaIntegralModels.JacobianMinorPatches.FractionRingRedCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.IsNoetherianRingCharZeroCondition

open MvPolynomial PDerivationLifts Matrix Arithmetic.CharZeroOpensCondition MinorPatches TensorProduct

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : OpenFrameMemberRedData R K g}

private theorem xMembership_48 (B : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] {ι : Type} {y : ι → K} {x : K} (hx : x ∈ submoduleLeSum R y) : x ∈ submoduleLeSum B y := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact Algebra.subset_adjoin hz
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply R B K]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

private def PolynomialMvPolynomialCondition_20 {ι : Type} (y : ι → K) (h : R) (x : K) : Prop :=
  ∃ N : ℕ, algebraMap R K h ^ N * x ∈ submoduleLeSum R y ∧ (algebraMap R K h = 0 → N = 0)

private theorem PolynomialMvPolynomialCondition_20.add {ι : Type} {y : ι → K} {h : R} {x x' : K} (hx : PolynomialMvPolynomialCondition_20 y h x)
    (hx' : PolynomialMvPolynomialCondition_20 y h x') : PolynomialMvPolynomialCondition_20 y h (x + x') := by
  obtain ⟨M, hM, hM0Impl⟩ := hx
  obtain ⟨N, hN, inlInr⟩ := hx'
  refine ⟨M + N, ?_, fun h0 => by rw [hM0Impl h0, inlInr h0]⟩
  have e : algebraMap R K h ^ (M + N) * (x + x') = algebraMap R K h ^ N * (algebraMap R K h ^ M * x) +
      algebraMap R K h ^ M * (algebraMap R K h ^ N * x') := by ring
  rw [e]
  exact add_mem (mul_mem (pow_mem ((submoduleLeSum R y).algebraMap_mem h) _) hM)
    (mul_mem (pow_mem ((submoduleLeSum R y).algebraMap_mem h) _) hN)

private theorem PolynomialMvPolynomialCondition_20.mul {ι : Type} {y : ι → K} {h : R} {x x' : K} (hx : PolynomialMvPolynomialCondition_20 y h x)
    (hx' : PolynomialMvPolynomialCondition_20 y h x') : PolynomialMvPolynomialCondition_20 y h (x * x') := by
  obtain ⟨M, hM, hM0Impl⟩ := hx
  obtain ⟨N, hN, inlInr⟩ := hx'
  refine ⟨M + N, ?_, fun h0 => by rw [hM0Impl h0, inlInr h0]⟩
  have e : algebraMap R K h ^ (M + N) * (x * x') =
      (algebraMap R K h ^ M * x) * (algebraMap R K h ^ N * x') := by ring
  rw [e]
  exact mul_mem hM hN

private theorem PolynomialMvPolynomialCondition_20.totalDegreeEqC {ι : Type} {y : ι → K} {h : R} {x : K} (hx : x ∈ submoduleLeSum R y) :
    PolynomialMvPolynomialCondition_20 y h x :=
  ⟨0, by rwa [pow_zero, one_mul], fun _ => rfl⟩

private theorem hbaseAdjoinInduction {ι : Type} (y : ι → K) (h : R) {x : K}
    (hx : x ∈ submoduleLeSum (localizationAwayMap K h) y) : PolynomialMvPolynomialCondition_20 y h x := by
  have hbase : ∀ b ∈ localizationAwayMap K h, PolynomialMvPolynomialCondition_20 y h b := fun b hb => by
    induction hb using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      subst hz
      by_cases h0 : algebraMap R K h = 0
      · exact PolynomialMvPolynomialCondition_20.totalDegreeEqC (by rw [h0, _root_.inv_zero]; exact zero_mem _)
      · exact ⟨1, by rw [pow_one, _root_.mul_inv_cancel₀ h0]; exact one_mem _, fun h' => absurd h' h0⟩
    | algebraMap r => exact PolynomialMvPolynomialCondition_20.totalDegreeEqC ((submoduleLeSum R y).algebraMap_mem r)
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hb
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨p, rfl⟩ := hz
    exact PolynomialMvPolynomialCondition_20.totalDegreeEqC (subsetAdjoinMem_2 R y p.1 p.2)
  | algebraMap b => exact hbase b b.2
  | add a b _ _ ha hb => exact ha.add hb
  | mul a b _ _ ha hb => exact ha.mul hb

private theorem coordEqDeriv {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : GenData F B) (c : F.carrierInProof_4) :
    ∃ (κ : Type) (_ : Fintype κ) (U V : κ → K), (∀ m, U m ∈ submoduleLeSum B F.coord) ∧
      (∀ m, V m ∈ submoduleLeSum R F.coord) ∧ ∀ j, F.carrierInProof_2 c j = ∑ m, U m * F.deriv j (V m) := by
  have hgr := π.denCoord.gradient F.origin c
  rw [π.hDenCoordIdentity_2] at hgr
  have hy : F.coord F.origin ≠ 0 := F.valueNeZero_16 F.origin
  suffices H : ∃ (κ : Type) (_ : Fintype κ) (U V : κ → K), (∀ m, U m ∈ submoduleLeSum B F.coord) ∧
      (∀ m, V m ∈ submoduleLeSum R F.coord) ∧ ∀ j, (F.coord F.origin ^ 4)⁻¹ * (F.coord F.origin ^ 4 • F.carrierInProof_2 c) j =
        ∑ m, U m * F.deriv j (V m) by
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := H
    refine ⟨κ, inferInstance, U, V, hU, hV, fun j => ?_⟩
    rw [← hrep j, Pi.smul_apply, smul_eq_mul, _root_.inv_mul_cancel_left₀ (pow_ne_zero 4 hy)]
  generalize F.coord F.origin ^ 4 • F.carrierInProof_2 c = v at hgr ⊢
  induction hgr using Submodule.span_induction with
  | mem v hvImpl =>
    obtain ⟨w, hw, a, b, rfl⟩ := hvImpl
    have hw' : w / F.coord F.origin ^ 2 ∈ submoduleLeSum B F.coord := (iteratedPreimage_2 B F.coord F.origin 2 ⟨w, hw⟩).2
    refine ⟨Bool, inferInstance, fun t => if t then w / F.coord F.origin ^ 2 * (F.coord b / F.coord F.origin) else -(w / F.coord F.origin ^ 2 * (F.coord a / F.coord F.origin)),
      fun t => if t then F.coord a / F.coord F.origin else F.coord b / F.coord F.origin, fun t => ?_, fun t => ?_, fun j => ?_⟩
    · cases t
      · exact neg_mem (mul_mem hw' (subsetAdjoinMem_2 B _ a F.origin))
      · exact mul_mem hw' (subsetAdjoinMem_2 B _ b F.origin)
    · cases t
      · exact subsetAdjoinMem_2 R _ b F.origin
      · exact subsetAdjoinMem_2 R _ a F.origin
    have hq : ∀ a, F.deriv j (F.coord a) = F.coord a / F.coord F.origin * F.deriv j (F.coord F.origin) + F.coord F.origin * F.deriv j (F.coord a / F.coord F.origin) :=
      fun a => by
        have := (F.deriv j).leibniz (F.coord a / F.coord F.origin) (F.coord F.origin)
        rwa [div_mul_cancel₀ _ hy, smul_eq_mul, smul_eq_mul] at this
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Pi.smul_apply, smul_eq_mul,
      π.deriv_eq, hq a, hq b]
    field_simp
    ring
  | zero =>
    exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun m => m.elim, fun m => m.elim,
      fun j => by simp⟩
  | add v v' _ _ hvImpl hv' =>
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := hvImpl
    obtain ⟨κ', _, U', V', hU', hV', hFibreIdentity⟩ := hv'
    refine ⟨κ ⊕ κ', inferInstance, Sum.elim U U', Sum.elim V V', fun m => ?_, fun m => ?_,
      fun j => ?_⟩
    · cases m
      · exact hU _
      · exact hU' _
    · cases m
      · exact hV _
      · exact hV' _
    rw [Fintype.sum_sum_type, Pi.add_apply, mul_add, hrep j, hFibreIdentity j]
    rfl
  | smul r v _ hvImpl =>
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := hvImpl
    refine ⟨κ, inferInstance, fun m => algebraMap B K r * U m, V,
      fun m => mul_mem ((submoduleLeSum B F.coord).algebraMap_mem r) (hU m), hV, fun j => ?_⟩
    rw [Pi.smul_apply, Algebra.smul_def, mul_left_comm, hrep j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring

private theorem algebraMapEqSum_5 {B S : Type} [CommRing B] [Algebra R B] [Algebra B K]
    (π : GenData F B) (L : Fin g → submoduleLeSum B F.coord → S) (ev : S → K)
    (hf : ∀ i v, algebraMap B K (π.expBound i) * ev (L i v) = π.denCoord.field π.base i v) {E : Type}
    (ι : E → F.carrierInProof_4) (e : E) {κ : Type} [Fintype κ] (U : κ → K) (V : κ → submoduleLeSum B F.coord)
    (hrep : ∀ j, F.carrierInProof_2 (ι e) j = ∑ m, U m * F.deriv j (V m)) (a : Fin g) :
    algebraMap B K (algebraMapMinor π ι e a) = ∑ m, U m * ev (L a (V m)) := by
  have hw : IsUnit (π.expBound a) := by
    unfold GenData.expBound arithmeticAbelianHeights_10
    split_ifs
    · exact isUnit_one
    · exact π.isUnitDenCoord
  refine mul_left_cancel₀ (hw.map (algebraMap B K)).ne_zero ?_
  rw [← map_mul, algebraMapMinor, mul_left_comm, Ring.mul_inverse_cancel _ hw, mul_one, Finset.mul_sum]
  have hf' : ∀ f, π.denCoord.field π.base a f =
      ∑ j, π.denCoord.polynomialMvPolynomial_7 π.base a j * F.deriv j f := fun f => by
    rw [π.denCoord.fieldEqVolume, ← π.denCoord.sumEqVolume]
    simp [π.deriv_eq]
  have e₁ : ∀ m, algebraMap B K (π.expBound a) * (U m * ev (L a (V m))) =
      ∑ j, U m * (π.denCoord.polynomialMvPolynomial_7 π.base a j * F.deriv j (V m)) := fun m => by
    rw [mul_left_comm, hf a (V m), hf', Finset.mul_sum]
  simp_rw [e₁]
  rw [Finset.sum_comm]
  have hc := π.denCoord.sumEqAlgebraMap_2 π.base a (ι e)
  rw [π.hDenCoordIdentity_2, π.evalIdentity_15] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hrep j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem factorialIdentity {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T]
    [Algebra B T] {π : GenData F B} {𝒟 : OrderCoordCarrier F B T} (hs : π.BaseAlgebraMapCondition 𝒟) (c : F.carrierInProof_3) :
    𝒟.pole c = 𝒟.red ↑(valInvSubtype B F.valueNeZero_16 F.origin c)⁻¹ := by
  rw [hs.2.2.2.2.1 c, hs.2.1]
  rfl

variable {h h' : R} {T T' : Type} [CommRing T] [Algebra (localizationAwayMap K h) T] [CommRing T']
  [Algebra (localizationAwayMap K h') T']

private theorem onFunEqRed {inrIdentitySubmodule originInProof_2 : Type} [CommRing inrIdentitySubmodule] [Algebra T inrIdentitySubmodule] [CommRing originInProof_2]
    [Algebra T' originInProof_2] {n n' : ℕ}
    {𝒟 : BaseRedAlgebraMapOnFunData g n n' F.carrierInProof_3 (localizationAwayMap K h) (submoduleLeSum (localizationAwayMap K h) F.coord) T inrIdentitySubmodule}
    {onBaseInProof : BaseRedAlgebraMapOnFunData g n n' F.carrierInProof_3 (localizationAwayMap K h') (submoduleLeSum (localizationAwayMap K h') F.coord) T' originInProof_2}
    (hb : 𝒟.base = algebraMap (localizationAwayMap K h) T) (hb' : onBaseInProof.base = algebraMap (localizationAwayMap K h') T')
    (hp : ∀ c, 𝒟.pole c = 𝒟.red ↑(valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin c)⁻¹)
    (hp' : ∀ c, onBaseInProof.pole c = onBaseInProof.red ↑(valInvSubtype (localizationAwayMap K h') F.valueNeZero_16 F.origin c)⁻¹)
    (ψ : 𝒟.OnFunMatrixMatrixOnFunData onBaseInProof)
    (hc : ∀ r, ψ.mvPolynomialInProof_36 (algebraMap (localizationAwayMap K h) T (algebraMap R _ r)) =
      algebraMap (localizationAwayMap K h') T' (algebraMap R _ r))
    {x : K} (hx : x ∈ submoduleLeSum R F.coord) (h₁ : x ∈ submoduleLeSum (localizationAwayMap K h) F.coord)
    (h₂ : x ∈ submoduleLeSum (localizationAwayMap K h') F.coord) : ψ.onFun (𝒟.red ⟨x, h₁⟩) = onBaseInProof.red ⟨x, h₂⟩ := by
  have hinv : ∀ c, ψ.onFun (𝒟.red ↑(valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin c)⁻¹) =
      onBaseInProof.red ↑(valInvSubtype (localizationAwayMap K h') F.valueNeZero_16 F.origin c)⁻¹ := fun c => by
    rw [← hp, ← hp', ψ.hOnFunEqPole]
  have hdir : ∀ c, ψ.onFun (𝒟.red ↑(valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin c)) =
      onBaseInProof.red ↑(valInvSubtype (localizationAwayMap K h') F.valueNeZero_16 F.origin c) := fun c => by
    refine left_inv_eq_right_inv (a := onBaseInProof.red ↑(valInvSubtype (localizationAwayMap K h') F.valueNeZero_16 F.origin c)⁻¹)
      ?_ ?_
    · rw [← hinv c, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    · rw [← map_mul, Units.inv_mul, map_one]
  revert h₁ h₂
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨a, c⟩, rfl⟩ := hz
    intro h₁ h₂
    have e₁ : (⟨_, h₁⟩ : submoduleLeSum (localizationAwayMap K h) F.coord) =
        ↑(valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin a) *
          ↑(valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin c)⁻¹ :=
      Subtype.ext (div_mul_div_cancel₀ (F.valueNeZero_16 F.origin)).symm
    have e₂ : (⟨_, h₂⟩ : submoduleLeSum (localizationAwayMap K h') F.coord) =
        ↑(valInvSubtype (localizationAwayMap K h') F.valueNeZero_16 F.origin a) *
          ↑(valInvSubtype (localizationAwayMap K h') F.valueNeZero_16 F.origin c)⁻¹ :=
      Subtype.ext (div_mul_div_cancel₀ (F.valueNeZero_16 F.origin)).symm
    rw [e₁, e₂, map_mul, map_mul, map_mul, hdir a, hinv c]
  | algebraMap r =>
    intro h₁ h₂
    have e₁ : (⟨algebraMap R K r, h₁⟩ : submoduleLeSum (localizationAwayMap K h) F.coord) =
        algebraMap (localizationAwayMap K h) _ (algebraMap R _ r) := Subtype.ext rfl
    have e₂ : (⟨algebraMap R K r, h₂⟩ : submoduleLeSum (localizationAwayMap K h') F.coord) =
        algebraMap (localizationAwayMap K h') _ (algebraMap R _ r) := Subtype.ext rfl
    rw [e₁, e₂, 𝒟.polynomialIdentityEqAlgebraMap_2, onBaseInProof.polynomialIdentityEqAlgebraMap_2, ψ.hOnFunEqAlgebraMap, hb, hb', hc]
  | add x x' hx hx' ihx hxIhx =>
    intro h₁ h₂
    have e₁ : (⟨x + x', h₁⟩ : submoduleLeSum (localizationAwayMap K h) F.coord) =
        ⟨x, xMembership_48 (localizationAwayMap K h) hx⟩ + ⟨x', xMembership_48 (localizationAwayMap K h) hx'⟩ := rfl
    have e₂ : (⟨x + x', h₂⟩ : submoduleLeSum (localizationAwayMap K h') F.coord) =
        ⟨x, xMembership_48 (localizationAwayMap K h') hx⟩ + ⟨x', xMembership_48 (localizationAwayMap K h') hx'⟩ := rfl
    simp only [e₁, e₂, RingHom.map_add, ihx (xMembership_48 (localizationAwayMap K h) hx) (xMembership_48 (localizationAwayMap K h') hx), hxIhx (xMembership_48 (localizationAwayMap K h) hx') (xMembership_48 (localizationAwayMap K h') hx')]
  | mul x x' hx hx' ihx hxIhx =>
    intro h₁ h₂
    have e₁ : (⟨x * x', h₁⟩ : submoduleLeSum (localizationAwayMap K h) F.coord) =
        ⟨x, xMembership_48 (localizationAwayMap K h) hx⟩ * ⟨x', xMembership_48 (localizationAwayMap K h) hx'⟩ := rfl
    have e₂ : (⟨x * x', h₂⟩ : submoduleLeSum (localizationAwayMap K h') F.coord) =
        ⟨x, xMembership_48 (localizationAwayMap K h') hx⟩ * ⟨x', xMembership_48 (localizationAwayMap K h') hx'⟩ := rfl
    simp only [e₁, e₂, RingHom.map_mul, ihx (xMembership_48 (localizationAwayMap K h) hx) (xMembership_48 (localizationAwayMap K h') hx), hxIhx (xMembership_48 (localizationAwayMap K h) hx') (xMembership_48 (localizationAwayMap K h') hx')]

private theorem matrixEqAlgebraMap_9 {inrIdentitySubmodule originInProof_2 : Type} [CommRing inrIdentitySubmodule] [Algebra T inrIdentitySubmodule] [CommRing originInProof_2]
    [Algebra T' originInProof_2] {n n' : ℕ} {π : GenData F (localizationAwayMap K h)} {π' : GenData F (localizationAwayMap K h')}
    {𝒟 : BaseRedAlgebraMapOnFunData g n n' F.carrierInProof_3 (localizationAwayMap K h) (submoduleLeSum (localizationAwayMap K h) F.coord) T inrIdentitySubmodule}
    {onBaseInProof : BaseRedAlgebraMapOnFunData g n n' F.carrierInProof_3 (localizationAwayMap K h') (submoduleLeSum (localizationAwayMap K h') F.coord) T' originInProof_2}
    (hb : 𝒟.base = algebraMap (localizationAwayMap K h) T) (hb' : onBaseInProof.base = algebraMap (localizationAwayMap K h') T')
    (hp : ∀ c, 𝒟.pole c = 𝒟.red ↑(valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin c)⁻¹)
    (hp' : ∀ c, onBaseInProof.pole c = onBaseInProof.red ↑(valInvSubtype (localizationAwayMap K h') F.valueNeZero_16 F.origin c)⁻¹)
    (hf : ∀ i v, algebraMap (localizationAwayMap K h) K (π.expBound i) * (𝒟.derivationInProof_7 i v : K) =
      π.denCoord.field π.base i v)
    (hf' : ∀ i v, algebraMap (localizationAwayMap K h') K (π'.expBound i) * (onBaseInProof.derivationInProof_7 i v : K) =
      π'.denCoord.field π'.base i v) (ψ : 𝒟.OnFunMatrixMatrixOnFunData onBaseInProof)
    (hc : ∀ r, ψ.mvPolynomialInProof_36 (algebraMap (localizationAwayMap K h) T (algebraMap R _ r)) =
      algebraMap (localizationAwayMap K h') T' (algebraMap R _ r))
    {E : Type} (ι : E → F.carrierInProof_4) (e : E) :
    ψ.matrix *ᵥ (fun i => ψ.mvPolynomialInProof_36 (algebraMap (localizationAwayMap K h) T (algebraMapMinor π ι e i))) =
      fun i => algebraMap (localizationAwayMap K h') T' (algebraMapMinor π' ι e i) := by
  classical
  obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := coordEqDeriv π (ι e)
  choose N hN inlInr using fun m => hbaseAdjoinInduction F.coord h (hU m)
  set H := algebraMap R K h with hH
  set M := ∑ m, N m with hM
  have computableInProof_142 : H ∈ submoduleLeSum R F.coord := (submoduleLeSum R F.coord).algebraMap_mem h
  have extInProof_24 : ∀ m, H ^ M * U m ∈ submoduleLeSum R F.coord := fun m => by
    have hle : N m ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact mul_mem (pow_mem computableInProof_142 _) (hN m)
  have hM0Impl : H = 0 → M = 0 := fun h0 => Finset.sum_eq_zero fun m _ => inlInr m h0
  let V₁ : κ → submoduleLeSum (localizationAwayMap K h) F.coord := fun m => ⟨V m, xMembership_48 _ (hV m)⟩
  let V₂ : κ → submoduleLeSum (localizationAwayMap K h') F.coord := fun m => ⟨V m, xMembership_48 _ (hV m)⟩
  have hc₁ := algebraMapEqSum_5 π _ _ hf ι e U V₁ hrep
  have hc₂ := algebraMapEqSum_5 π' _ _ hf' ι e U V₂ hrep
  let χ : submoduleLeSum (localizationAwayMap K h) F.coord →+* _ := ψ.onFun.comp 𝒟.red
  let u : submoduleLeSum (localizationAwayMap K h) F.coord := ⟨H ^ M, xMembership_48 _ (pow_mem computableInProof_142 _)⟩
  have hu : IsUnit (χ u) := by
    refine IsUnit.map _ ?_
    by_cases h0 : H = 0
    · have e : u = 1 := Subtype.ext (by simp [u, hM0Impl h0])
      rw [e]
      exact isUnit_one
    · have hinv : H⁻¹ ∈ submoduleLeSum (localizationAwayMap K h) F.coord :=
        (submoduleLeSum (localizationAwayMap K h) F.coord).algebraMap_mem ⟨H⁻¹, Algebra.subset_adjoin rfl⟩
      have e : u = (⟨H, xMembership_48 _ computableInProof_142⟩ : submoduleLeSum (localizationAwayMap K h) F.coord) ^ M :=
        Subtype.ext (by simp [u])
      rw [e]
      exact IsUnit.pow M ⟨Units.mkOfMulEqOne _ ⟨H⁻¹, hinv⟩ (Subtype.ext (_root_.mul_inv_cancel₀ h0)), rfl⟩
  have hs₁ : ∀ a, algebraMap (localizationAwayMap K h) (submoduleLeSum (localizationAwayMap K h) F.coord) (algebraMapMinor π ι e a) =
      ∑ m, ⟨U m, hU m⟩ * 𝒟.derivationInProof_7 a (V₁ m) := fun a => Subtype.ext (by simpa using hc₁ a)
  have hV₂ : ∀ m, onBaseInProof.red (V₂ m) = ψ.onFun (𝒟.red (V₁ m)) := fun m =>
    (onFunEqRed hb hb' hp hp' ψ hc (hV m) (V₁ m).2 (V₂ m).2).symm
  funext b
  apply onBaseInProof.injective
  refine hu.mul_left_cancel ?_
  have hL : algebraMap T' _ ((ψ.matrix *ᵥ fun i => ψ.mvPolynomialInProof_36 (algebraMap (localizationAwayMap K h) T
      (algebraMapMinor π ι e i))) b) = ∑ m, χ ⟨U m, hU m⟩ * onBaseInProof.red (onBaseInProof.derivationInProof_7 b (V₂ m)) := by
    have e₁ : ∀ a, algebraMap T' _ (ψ.mvPolynomialInProof_36 (algebraMap (localizationAwayMap K h) T (algebraMapMinor π ι e a))) =
        ∑ m, χ ⟨U m, hU m⟩ * ψ.onFun (𝒟.field a (𝒟.red (V₁ m))) := fun a => by
      rw [← ψ.hOnFunEqAlgebraMap, ← hb, ← 𝒟.polynomialIdentityEqAlgebraMap_2, hs₁ a, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, map_mul, 𝒟.hFieldEqRed]
      rfl
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, e₁, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have k₁ := (onBaseInProof.hFieldEqRed b (V₂ m)).symm.trans ((congrArg (onBaseInProof.field b) (hV₂ m)).trans
      (ψ.hFieldEqMatrix b _))
    simp only [Algebra.smul_def] at k₁
    refine Eq.trans ?_ (congrArg (χ ⟨U m, hU m⟩ * ·) k₁).symm
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hIsUnitEqUnit : χ u = onBaseInProof.red ⟨H ^ M, xMembership_48 _ (pow_mem computableInProof_142 _)⟩ :=
    onFunEqRed hb hb' hp hp' ψ hc (pow_mem computableInProof_142 _) _ _
  have measurableSetInProof_34 : ∀ m, χ u * χ ⟨U m, hU m⟩ =
      onBaseInProof.red ⟨H ^ M * U m, xMembership_48 _ (extInProof_24 m)⟩ := fun m =>
    (map_mul χ u ⟨U m, hU m⟩).symm.trans (onFunEqRed hb hb' hp hp' ψ hc (extInProof_24 m) _ _)
  have hRHSImpl : χ u * algebraMap T' _ (algebraMap (localizationAwayMap K h') T' (algebraMapMinor π' ι e b)) =
      onBaseInProof.red (⟨H ^ M, xMembership_48 _ (pow_mem computableInProof_142 _)⟩ *
        algebraMap (localizationAwayMap K h') (submoduleLeSum (localizationAwayMap K h') F.coord) (algebraMapMinor π' ι e b)) := by
    simp only [RingHom.map_mul, onBaseInProof.polynomialIdentityEqAlgebraMap_2, hb', hIsUnitEqUnit]
  refine (congrArg (χ u * ·) hL).trans (Eq.trans ?_ hRHSImpl.symm)
  simp only [Finset.mul_sum, ← mul_assoc, measurableSetInProof_34, ← RingHom.map_mul, ← map_sum]
  refine congrArg _ (Subtype.ext ?_)
  have := hc₂ b
  simp only [AddSubmonoidClass.coe_finset_sum, Subalgebra.coe_mul] at this ⊢
  rw [show ((algebraMap (localizationAwayMap K h') (submoduleLeSum (localizationAwayMap K h') F.coord) (algebraMapMinor π' ι e b) :
    submoduleLeSum (localizationAwayMap K h') F.coord) : K) = algebraMap (localizationAwayMap K h') K (algebraMapMinor π' ι e b) from rfl, this,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

public theorem letIAlgebra_2 : RedCondition := by
  intro R K E _ _ _ g F ι k _ ρ h h' T T' _ _ _ _ _ _ _ _ P P' φ e
  letI := P.algebra
  letI := P'.algebra
  have hc : ∀ r, φ.mvPolynomialInProof_36 (algebraMap (localizationAwayMap K h) T (algebraMap R _ r)) =
      algebraMap (localizationAwayMap K h') T' (algebraMap R _ r) := fun r => by
    rw [P.algebraMap_eq, P'.algebraMap_eq]
    exact φ.hMvPolynomialEqCoord (ρ.red r)
  have e₁ := P.standard.1
  have e₂ := P'.standard.1
  change φ.matrix *ᵥ (fun i => φ.mvPolynomialInProof_36 (P.subgroupGtArithmeticAction.base (algebraMapMinor P.patch ι e i))) =
    fun i => P'.subgroupGtArithmeticAction.base (algebraMapMinor P'.patch ι e i)
  rw [e₁, e₂]
  exact matrixEqAlgebraMap_9 P.standard.1 P'.standard.1 (factorialIdentity P.standard) (factorialIdentity P'.standard)
    P.standard.2.2.2.2.2.2 P'.standard.2.2.2.2.2.2 φ.toOnFunMatrixMatrixOnFunData hc ι e

end Arithmetic.AbelianHeights.ThetaNullHeight.IsNoetherianRingCharZeroCondition
