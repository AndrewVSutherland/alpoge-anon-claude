import P.IntegralShimuraModels.IntegralExpansions.ConstantZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusCongruences
open MvPowerSeries IsLocalRing PureShimura.GradedRingModels PureShimura.IntegralExpansions PureShimura.IntegralExpansions.P PureShimura.HeckeFrobenius
open PureShimura.GradedRingModels.subgroupInProof hiding X ext
open LieSubmoduleSubmoduleCondition_2 (valuationSubringTotalDegree)

theorem pderivEqMvPowerSeries {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : σ) (F : MvPowerSeries σ R) :
    pderiv i (map f F) = map f (pderiv i F) := MvPowerSeries.ext fun a => by simp [coeff_pderiv]
theorem algI {σ k : Type} [Field k] {p : ℕ} (hp : p.Prime) [CharP k p] (c : σ → k) (P : MvPolynomial σ ℤ)
    (h : MvPolynomial.aeval (fun b => (C (c b) + X b : MvPowerSeries σ k)) P = 0) (μ : σ →₀ ℕ) : (p : ℤ) ∣ P.coeff μ := by
  classical
  have := Fact.mk hp
  have := NoZeroDivisors.to_isDomain (MvPowerSeries σ k)
  let χ := MvPolynomial.eval₂Hom ((C (σ := σ)).comp (ZMod.castHom (dvd_refl p) k)) fun b => C (c b) + X b
  have d : ∀ j Q, χ (MvPolynomial.pderiv j Q) = pderiv j (χ Q) := fun j Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [χ]
    | add P Q a b => simp only [map_add, a, b]
    | mul_X P l a =>
      simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, a]
      congr 2
      by_cases e : l = j <;> simp [χ, e]
  have := MvPolynomial.ext_iff.1 (pEqZero_7 (RingHom.ker χ) (RingHom.ker_isPrime χ) (fun j Q b => by
    rw [RingHom.mem_ker, d, b, map_zero]) (P.map (Int.castRingHom _)) (.trans (RingHom.congr_fun (f := χ.comp (MvPolynomial.map _))
      (g := (MvPolynomial.aeval fun b => (C (c b) + X b : MvPowerSeries σ k)).toRingHom)
        (MvPolynomial.ringHom_ext (by simp) (by simp [χ])) P) h)) μ
  replace this := this.trans (show _ = 0 by simp)
  rwa [MvPolynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p j : ℕ} {f : T.R} {w w' : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ : T.G}
  {s s' : ℂˣ} {Φ Φ' : valuationSubringArithmeticAction T} {x : T.X} {I : toLexInProof m} {τ : matrixInProof_7 T}
theorem subringIffIsLocalRing {σ : Type} (F : MvPowerSeries σ V) : subringInProof_5 V (map V.subtype F) ↔ map (residue V) F = 0 :=
  (sMODIffPow ⟨_, F, rfl⟩).trans (by rw [subtypeEqResidue])
theorem subringPderiv {σ : Type} {F : MvPowerSeries σ ℂ} (h : subringInProof_21 V F) (i : σ) : subringInProof_21 V (pderiv i F) := fun a => by
  rw [coeff_pderiv]; exact mul_mem (h _) (add_mem (natCast_mem _ _) (one_mem _))
theorem subringMvPowerSeries_3 {σ : Type} : subringInProof_5 V (0 : MvPowerSeries σ ℂ) := fun a => by simp
theorem subringMvPowerSeries_10 {σ : Type} {c : ℂ} (h : V.valuation c < 1) : subringInProof_5 V (C c : MvPowerSeries σ ℂ) := fun a => by
  classical
  rw [coeff_C]; split_ifs; exacts [h, by simp]
variable (V) in
def subringMvPowerSeries (σ : Type) : Subring (MvPowerSeries σ ℂ) where
  carrier := {F | subringInProof_21 V F ∧ ∀ b, subringInProof_5 V (pderiv b F)}
  mul_mem' a b := ⟨subringInProof_79 a.1 b.1, fun i => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact addIdentity_37 (by rw [mul_comm]; exact mulMemNonunits (b.2 i) a.1) (by rw [mul_comm]; exact mulMemNonunits (a.2 i) b.1)⟩
  one_mem' := ⟨subringIffSubtype.2 (one_mem _), fun i => by simpa using subringMvPowerSeries_3⟩
  add_mem' a b := ⟨fun i => add_mem (a.1 i) (b.1 i), fun i => by rw [map_add]; exact addIdentity_37 (a.2 i) (b.2 i)⟩
  zero_mem' := ⟨subringIffSubtype.2 (zero_mem _), fun i => by simpa using subringMvPowerSeries_3⟩
  neg_mem' a := ⟨fun i => neg_mem (a.1 i), fun i => by simpa using subringInProof_67 subringMvPowerSeries_3 (a.2 i)⟩
theorem mvPowerSeriesSubringMem {σ : Type} {c : ℂ} (h : c ∈ V) : C c ∈ subringMvPowerSeries V σ := ⟨subringMvPowerSeries_7 h, fun i => by simpa using subringMvPowerSeries_3⟩
theorem fMembership_26 {σ : Type} {F : MvPowerSeries σ ℂ} (h : subringInProof_5 V F) : F ∈ subringMvPowerSeries V σ := ⟨subringInProof_111 h, fun i a => by
  rw [coeff_pderiv]; exact small (h _) (add_mem (natCast_mem _ _) (one_mem _))⟩
theorem powMembership_20 {σ : Type} {F : MvPowerSeries σ ℂ} (l : V.valuation p < 1) (h : subringInProof_21 V F) : F ^ p ∈ subringMvPowerSeries V σ :=
  ⟨subringIffSubtype.2 (pow_mem (subringIffSubtype.1 h) p), fun i => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← map_natCast C]
    exact mulMemNonunits (subringMvPowerSeries_10 l) (subringInProof_79 (subringIffSubtype.2 (pow_mem (subringIffSubtype.1 h) _)) (subringPderiv h i))⟩
theorem valuationLtOne_28 (G : TwoFamGenSymData m V p) : V.valuation p < 1 := G.2.elim fun _ ⟨_, _, h⟩ => h.2.existsMvPolynomialTotalDegree.1
theorem evalEqZero_11 (G : TwoFamGenSymData m V p) (c : OverValuationCondition m V x I τ) : V.valuation (T.ev x (m.z (I 0))) = 1 := by
  obtain ⟨a, -, u⟩ := c.2.1
  have e := m.vMembership (K := ⊤) c.1.1
  simp only [prodMemF, map_mul (T.ev x)] at u
  exact (valuationIdentity_14 (c.1.1 _) (e _ (topMembership G I)) (valuationIdentity_14 (e _ (m.aevalMemDegree V a)) (mul_mem (c.1.1 _) (e _ (topMembership G I))) u).2).1
def aevalEqZero (I : toLexInProof m) (a : Fin T.n → Fin p) : T.R := ∏ b, m.z (I 0) ^ (p - a b) * m.z (I b.succ) ^ (a b).1
theorem matrixMembership_32 (a : Fin T.n → Fin p) : aevalEqZero I a ∈ m.A V ⊤ ∧ T.matrixInProof_16 (∑ _ : Fin T.n, p) (aevalEqZero I a) :=
  ⟨prod_mem fun _ _ => mul_mem (pow_mem (m.lamMembership V _) _) (pow_mem (m.lamMembership V _) _), matrixMembership_11 _ fun b _ => by
    simpa using totalDegreeLeC (matrixInProof_301 (I 0) (p - a b)) (matrixInProof_301 (I b.succ) (a b))⟩
theorem subringInProof_239 (G : TwoFamGenSymData m V p) (c : OverValuationCondition m V x I τ) (F : (Fin T.n → Fin p) → matrixInProof_9 T ℂ) (h : ∀ a, F a ∈ subringMvPowerSeries V _)
    (e : subringInProof_5 V (∑ a, F a * τ (aevalEqZero I a))) (a) : subringInProof_5 V (F a) := by
  have := isLocalRingIffValuation G.1 (valuationLtOne_28 G)
  choose F' r using fun a => subringIffSubtype.1 (h a).1
  let t : Fin (T.n + 1) → matrixInProof_9 T (ResidueField V) := fun b => C (residue V ⟨_, c.1.1 (I b)⟩) + X b
  have e : ∑ a, map (residue V) (F' a) * (∏ b, t 0 ^ (p - a b)) * ∏ b, t b.succ ^ (a b).1 = 0 := by
    have := (subringIffIsLocalRing (∑ a, F' a * ∏ b, (C ⟨_, c.1.1 (I 0)⟩ + X 0) ^ (p - a b) * (C ⟨_, c.1.1 (I b.succ)⟩ + X b.succ) ^ (a b).1)).1
      (by simpa [aevalEqZero, r, c.2.2.2] using e)
    simpa [t, Finset.prod_mul_distrib, mul_assoc] using this
  have := valueEqZero_69 p (fun k l n => by
    rw [← map_natCast C]
    exact (IsUnit.mk0 _ fun z => l.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero n) ((CharP.cast_eq_zero_iff _ p k).1 z))).map _) T.n
    (fun i => pderiv i.succ) (fun i => t i.succ) (fun i l => by simp [t, pderiv_X, Pi.single_apply, eq_comm]) _ (fun i a => by
      rw [Derivation.leibniz, pderivEqMvPowerSeries, (subringIffIsLocalRing (pderiv _ _)).1 (by rw [← pderivEqMvPowerSeries, r]; exact (h a).2 _), Finset.prod_pow_eq_pow_sum, Derivation.leibniz_pow]
      simp [t, pderiv_X, Pi.single_apply, (Fin.succ_ne_zero i).symm]) e a
  rw [← r, subringIffIsLocalRing]
  refine (mul_eq_zero.1 this).resolve_right (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ fun z => ?_)
  exact ((valuationEqOne_14 ⟨_, c.1.1 (I 0)⟩).1 (by simpa [t] using congrArg constantCoeff z)).ne (evalEqZero_11 G c)

variable (m V p) in
def RingExpCharProveClosedDistance (Φ : valuationSubringArithmeticAction T) (w : ValuationSubring T.Ω) : Prop := m.valuationInProof V w ∧ m.valuationInProof V (bkImpl Φ w) ∧ ∃ (d : ℕ) (μ : (Fin T.n → Fin p) → T.R), (∀ a, μ a ∈ m.A V ⊤ ∧ T.matrixInProof_16 d (μ a)) ∧
  ∀ k (c : _ → m.A V ⊤), (∀ a, T.matrixInProof_16 k (c a).1) → w.valuation (T.ι (∑ a, Φ (c a).1 * μ a)) < 1 → ∀ a, c a ∈ m.aevalIdentity_2 V ⊤
variable (p Φ) in
abbrev continuousAtGt (i l : m.κ) : T.R := Φ (m.z i) * m.z l ^ p - Φ (m.z l) * m.z i ^ p
variable (m V p) in
structure ValuationSubringValuationMemMvData (Φ : valuationSubringArithmeticAction T) (w : ValuationSubring T.Ω) : Prop where
  valuationLtIsAlgebraic : m.valuationInProof V w
  mem : ∀ i, T.ι (Φ (m.z i)) ∈ w
  one : ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1
  fr : ∀ i l : m.κ, w.valuation (T.ι (continuousAtGt p Φ i l)) < 1
variable (m V A w) in
def ProjectiveVarietiesCondition_5 : Prop := ∀ γ ∈ m.Γ, (∀ j, ∀ f ∈ m.B V A, T.matrixInProof_16 j f → w.valuation (T.ι (T.ρ γ f)) < 1 → w.valuation (T.ι f) < 1) → γ ∈ A
theorem iffIffValuation : T.ι f ∈ bkImpl Φ w ↔ T.ι (Φ f) ∈ w := iff_of_eq (congrArg (· ∈ w) (isFractionRingRingEquivOfRingEquivEq _ f))
theorem valuationIff_17 : (bkImpl Φ w).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (Φ f)) < 1 :=
  (distLeAdd.T.comapIffValuation_8 _ _ _).trans (iff_of_eq (congrArg (w.valuation · < 1) (isFractionRingRingEquivOfRingEquivEq _ f)))
theorem valuationInProof_23 (u : m.valuationInProof V w) (a : γ ∈ m.Γ) : m.valuationInProof V (bkImpl (T.ρ γ) w) := u.comapSubmodule a
theorem matrixMembership_20 (b : PbImpl s g Φ) (i l : m.κ) : T.matrixInProof_16 (1 + p) (continuousAtGt p Φ i l) ∧ continuousAtGt p Φ i l ∈ T.aevalEqU (m.Γ ⊓ cjImpl g m.Γ) :=
  have z := fun i => wMemSubmodule (H := m.Γ) (A := m.Γ ⊓ cjImpl g m.Γ) inf_le_left (m.fMembership_2 i)
  ⟨totalDegreeLeA_2 (totalDegreeLeC ((matrixInProof_237 b).2 (m.z1Impl i)) (matrixInProof_301 l p)) (totalDegreeLeC ((matrixInProof_237 b).2 (m.z1Impl l)) (matrixInProof_301 i p)), (subgroupRingAut _).sub_mem
    ((subgroupRingAut _).mul_mem (subEqZeroMatrixMembershipEq b (m.fMembership_2 i)) ((subgroupRingAut _).pow_mem (z l) p)) ((subgroupRingAut _).mul_mem (subEqZeroMatrixMembershipEq b (m.fMembership_2 l)) ((subgroupRingAut _).pow_mem (z i) p))⟩
theorem inrEqPow (u : m.valuationInProof V w) (i : m.κ) : T.ι (m.z i) ∈ w := (u (onePointSubfield m V i)).1
theorem valuationEqOne_41 (G : TwoFamGenSymData m V p) (u : m.valuationInProof V w) : ∃ i, w.valuation (T.ι (m.z i)) = 1 := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨c, k, e⟩ := G.valuationEqOne_48 u
  exact (AlgebraicNumbersMatrixIntermediate.valueEqZero_7 k).imp fun i => (AlgebraicNumbersMatrixIntermediate.valuationIffSupport T.ι w (inrEqPow u) c).1 e i
theorem ValuationSubringValuationMemMvData.valuationEqOne_12 (F : ValuationSubringValuationMemMvData m V p Φ w) {l : m.κ} (h : w.valuation (T.ι (m.z l)) = 1) : w.valuation (T.ι (Φ (m.z l))) = 1 := by
  obtain ⟨i, e⟩ := F.one
  have := F.fr l i
  simp only [map_sub, map_mul T.ι, map_pow T.ι] at this
  exact (valuationIdentity_14 (F.mem l) (pow_mem (inrEqPow F.valuationLtIsAlgebraic i) p) (isOpenMemTarget (by simp [e, h]) this)).1
theorem ValuationSubringValuationMemMvData.iterateAttributeLe (F : ValuationSubringValuationMemMvData m V p Φ w) : ∀ a ∈ m.A V ⊤, T.ι (Φ a) ∈ w := m.powBoundInProof_5 (S := w.toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
  (fun c a => show T.ι (Φ _) ∈ w by rw [AlgEquiv.commutes]; exact (F.valuationLtIsAlgebraic.coeffEqSupport c).2 a) F.mem
theorem ValuationSubringValuationMemMvData.isIntegralAdjoin (ge : SubfieldSubringCondition) (ijImpl : ValuationSubringAevalCondition) (G : TwoFamGenSymData m V p) (b : PbImpl s g Φ) (F : ValuationSubringValuationMemMvData m V p Φ w) : RingExpCharProveClosedDistance m V p Φ w := by
  obtain ⟨x, k⟩ : ∃ x, m.Pt V x := G.2.elim fun _ ⟨_, _, h⟩ => h.2.aevalIdentity_3
  obtain ⟨I, τ, c⟩ := (ijImpl T m V p G x).1 k
  replace ijImpl := (ijImpl T m V p G x).2 I τ c
  have u0 : w.valuation (T.ι (m.z (I 0))) = 1 := F.valuationLtIsAlgebraic.mvPolynomialIdentity (a := onePointSubfield m V _) fun h => (AlgebraicNumbersMatrixIntermediate.aevalIdentityEqMvPolynomial k.1 h).ne (evalEqZero_11 G c)
  have u1 := F.valuationEqOne_12 u0
  let ν := T.ι (m.z (I 0)) ^ p / T.ι (Φ (m.z (I 0)))
  have primrecGtUnpair : w.valuation ν = 1 := by simp [ν, u0, u1]
  let ψ := mapDomainEqDegree (T.ι.comp (Φ : T.R →+* T.R)) ν
  have d : ∀ j f, T.matrixInProof_16 j f → ψ f = ν ^ j * T.ι (Φ f) := fun j f d => (powIdentity_112 _ _ d).trans (mul_comm _ _)
  have z : ∀ i, w.valuation (ψ (m.z i) - T.ι (m.z i ^ p)) < 1 := fun i => by
    have : T.ι (Φ (m.z (I 0))) ≠ 0 := (valuationIffCoeff.1 u1).1
    rw [← valuationIdentity_26 u1, d 1 _ (m.z1Impl i)]
    convert F.fr i (I 0) using 2
    simp only [ν, map_sub, map_mul, map_pow]; field_simp
  have hPowBoundIdentity_32 : ∀ a ∈ m.A V ⊤, ψ a ∈ w := m.powBoundInProof_5 (S := w.toSubring.comap ψ) (fun c a => show ψ _ ∈ w by
    rw [d 0 _ (matrixAlgebraMap c)]; exact mul_mem (pow_mem (oMembership_3 primrecGtUnpair) 0) (F.iterateAttributeLe _ (m.supportedMembership a))) fun i => show ψ _ ∈ w by
    rw [d 1 _ (m.z1Impl i)]; exact mul_mem (pow_mem (oMembership_3 primrecGtUnpair) 1) (F.mem i)
  let r : ∀ φ : T.R →+* T.Ω, (∀ a ∈ m.A V ⊤, φ a ∈ w) → m.A V ⊤ →+* ResidueField w := fun φ h =>
    (residue w).comp ((φ.comp (m.A V ⊤).subtype).codRestrict w fun a => h a a.2)
  have tendstoGtAtTop : ∀ φ h a, r φ h a = 0 ↔ w.valuation (φ a.1) < 1 := fun φ h a => valuationEqOne_14 _
  have r1 : ∀ a a', r ψ hPowBoundIdentity_32 a = r T.ι (fun a h => (F.valuationLtIsAlgebraic ⟨a, h⟩).1) a' ↔ w.valuation (ψ a.1 - T.ι a'.1) < 1 := fun a a' =>
    sub_eq_zero.symm.trans ((iff_of_eq (congrArg (· = 0) (map_sub (residue w) _ _).symm)).trans (valuationEqOne_14 _))
  have sp : m.aevalIdentity_2 V ⊤ ≤ RingHom.ker (r (T.ι.comp (Φ : T.R →+* T.R)) F.iterateAttributeLe) := Ideal.span_le.2 fun a ⟨e, l, q⟩ => (tendstoGtAtTop _ _ a).2 (by
    rw [q]; show w.valuation (T.ι (Φ _)) < 1; rw [AlgEquiv.commutes]; exact (F.valuationLtIsAlgebraic.valuationIff_11 e).2 l)
  have gb : m.valuationInProof V (bkImpl Φ w) := fun a => ⟨iffIffValuation.2 (F.iterateAttributeLe a a.2), valuationIff_17.trans ((tendstoGtAtTop _ F.iterateAttributeLe a).symm.trans ⟨ge T m V p G _ _ (onePointSubfield m V ∘ I) I
      (fun _ => rfl) sp (fun P q => ?_) a, fun h => sp h⟩)⟩
  · let S := (((subringMvPowerSeries V _).comap ((τ : T.R →+* matrixInProof_9 T ℂ).comp (m.A V ⊤).subtype)).map (r T.ι fun a h => (F.valuationLtIsAlgebraic ⟨a, h⟩).1)).comap (r ψ hPowBoundIdentity_32)
    have S1 : m.A V ⊤ ≤ S.map (m.A V ⊤).subtype := m.powBoundInProof_5 (fun e a => ⟨⟨_, m.supportedMembership a⟩, ⟨⟨_, m.supportedMembership a⟩, show τ (algebraMap _ _ e) ∈ subringMvPowerSeries V _ by
      rw [AlgHom.commutes]; exact mvPowerSeriesSubringMem a, ((r1 _ _).2 (by simp [d 0 _ (matrixAlgebraMap e)])).symm⟩, rfl⟩) fun i => ⟨onePointSubfield m V i, ⟨onePointSubfield m V i ^ p,
        show τ (m.z i ^ p) ∈ subringMvPowerSeries V _ by rw [map_pow]; exact powMembership_20 (valuationLtOne_28 G) (ijImpl (onePointSubfield m V i)).1, ((r1 _ _).2 (z i)).symm⟩, rfl⟩
    refine ⟨F.valuationLtIsAlgebraic, gb, _, aevalEqZero I, matrixMembership_32, fun j a h e i => (gb _).2.1 (valuationIff_17.2 ?_)⟩
    choose a' a1 a2 using fun i => show ∃ a' : m.A V ⊤, τ a'.1 ∈ subringMvPowerSeries V _ ∧ w.valuation (ψ (a i).1 - T.ι a'.1) < 1 by
      obtain ⟨_, ⟨a', a1, a2⟩, a3⟩ := S1 (a i).2
      exact ⟨a', a1, (r1 _ _).1 (Subtype.ext a3 ▸ a2.symm)⟩
    have wittVector : w.valuation (ν ^ j) = 1 := by simp [primrecGtUnpair]
    have := subringInProof_239 G c _ a1 (by
      have := (ijImpl _).2.2 ((F.valuationLtIsAlgebraic (∑ i, a' i * ⟨_, (matrixMembership_32 (I := I) i).1⟩)).2.1 (by
        rw [← valuationIdentity_26 wittVector] at e
        convert w.valuation.map_sub_lt e (w.valuation.map_sum_lt (s := Finset.univ) one_ne_zero fun i _ =>
          small (a2 i) (F.valuationLtIsAlgebraic ⟨_, (matrixMembership_32 (I := I) i).1⟩).1) using 2
        simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, map_sum, map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, d j _ (h _)]
        exact Finset.sum_congr rfl fun _ _ => by ring))
      simpa using this) i
    rw [← valuationIdentity_26 wittVector, ← d j _ (h i), ← sub_add_cancel (ψ _) (T.ι (a' i).1)]
    exact w.valuation.map_add_lt (a2 i) ((F.valuationLtIsAlgebraic _).2.2 ((ijImpl _).2.1 this))
  have := Fact.mk G.1
  have := isLocalRingIffValuation G.1 (show w.valuation p < 1 by simpa using (F.valuationLtIsAlgebraic.valuationIff_11 p).2 (by simpa using valuationLtOne_28 G))
  have := isLocalRingIffValuation G.1 (valuationLtOne_28 G)
  set a := MvPolynomial.aeval (onePointSubfield m V ∘ I) P with ha
  have e : r ψ hPowBoundIdentity_32 a = 0 := (tendstoGtAtTop _ _ a).2 (valuationLtOne_43 ψ fun k => by
    rw [d k _ (matrixGam _ k), ← coeffMatrixEq b]
    exact qNeAeval (pow_mem (oMembership_3 primrecGtUnpair) k) (valuationLtOne_91 (f := Φ a.1) G F.valuationLtIsAlgebraic (fun k => by rw [coeffMatrixEq b]; exact F.iterateAttributeLe _ (m.gamMemTop a.2 k)) ((tendstoGtAtTop _ F.iterateAttributeLe a).1 q) k))
  have := RingHom.congr_fun (f := (r ψ hPowBoundIdentity_32).comp (MvPolynomial.aeval (onePointSubfield m V ∘ I)).toRingHom) (g := (frobenius _ p).comp
    ((r T.ι fun a h => (F.valuationLtIsAlgebraic ⟨a, h⟩).1).comp (MvPolynomial.aeval (onePointSubfield m V ∘ I)).toRingHom)) (MvPolynomial.ringHom_ext (by simp) fun i => by
      simpa [frobenius_def] using (r1 (onePointSubfield m V (I i)) (onePointSubfield m V (I i) ^ p)).2 (z _)) P
  have := (ijImpl a).2.2 ((F.valuationLtIsAlgebraic a).2.1 ((tendstoGtAtTop T.ι (fun a h => (F.valuationLtIsAlgebraic ⟨a, h⟩).1) a).1 (frobenius_inj _ p ((this.symm.trans e).trans (map_zero _).symm))))
  refine algI G.1 (fun i => residue V ⟨_, k.1 (I i)⟩) P (.trans ?_ ((subringIffIsLocalRing (MvPolynomial.aeval (fun i => C ⟨_, k.1 (I i)⟩ + X i) P)).1 ?_))
  · exact RingHom.congr_fun (f := (MvPolynomial.aeval _).toRingHom) (g := (map (residue V)).comp (MvPolynomial.aeval _).toRingHom)
      (MvPolynomial.ringHom_ext (by simp) (by simp)) P
  · exact RingHom.congr_fun (f := ((τ : T.R →+* matrixInProof_9 T ℂ).comp (m.A V ⊤).subtype).comp (MvPolynomial.aeval (onePointSubfield m V ∘ I)).toRingHom)
      (g := (map V.subtype).comp (MvPolynomial.aeval fun i => C ⟨_, k.1 (I i)⟩ + X i).toRingHom)
      (MvPolynomial.ringHom_ext (by simp) fun i => by simpa [onePointSubfield] using c.2.2.2 i) P ▸ this

end PureShimura.FrobeniusCongruences
