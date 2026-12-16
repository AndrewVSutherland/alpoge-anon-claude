import P.PadicFrobeniusMethod.EtaleChartHenselLifting.DotProductNegDvdZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.IsOpenConvexCondition
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices
open PureShimura.FrobeniusLifts (PadEtaleLamValuationBoundLeData valuationBound_17 elimMono_2 flatInProof_2 spanInProof_3 atomBound spanInProof_2 flatStarIdentity Et cEqZero)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ Λ' : ChevalleyGroups.LtImpl l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : HasDerivAtCondition n m R} {b : HasDerivAtCondition n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : FlipCondition n A}
  {Z Z' : MatrixMvPolynomialCondition n A}

variable {U V : PadEtaleLamMvPolynomialMvPowerData p W m} {σ : W →+* W}
local notation "mk" => Ideal.Quotient.mk
theorem existsExistsUniqueCongrAndCongr (el : IdealIsAdicCompleteCondition) (hp : p.Prime) (U : PadEtaleLamMvPolynomialMvPowerData p W m) {I : Ideal B} (c : IsAdicComplete I B) (u : (p : B) ∈ I) (w : W →+* B)
    (τ : Fin m → B) (y : U.S →+* B ⧸ I) (h1 : ∀ a, y (U.j a) = mk I (w a)) (h2 : ∀ i, y (U.t i) = mk I (τ i)) :
    ∃! y' : U.S →+* B, (∀ f, mk I (y' f) = y f) ∧ y'.comp U.j = w ∧ ∀ i, y' (U.t i) = τ i :=
  (existsUnique_congr fun _ => and_congr RingHom.ext_iff ⟨fun e => ⟨RingHom.ext fun a => by simpa using RingHom.congr_fun e (.C a),
    fun i => by simpa using RingHom.congr_fun e (.X i)⟩, fun e => MvPolynomial.ringHom_ext
      (fun a => by simpa using RingHom.congr_fun e.1 a) fun i => by simpa using e.2 i⟩).1 (el p _ _ B _ hp U.pad U.etaleLam I c u
    (MvPolynomial.eval₂Hom w τ) y (MvPolynomial.ringHom_ext (by simpa using h1) (by simpa using h2)))
theorem idealQuotient_15 (el : IdealIsAdicCompleteCondition) (w : valuationSubringInProof_5 p W) (U : PadEtaleLamMvPolynomialMvPowerData p W m) : Et p U.t := fun B _ I c u x τ h => by
  obtain ⟨y, ⟨a, -, d⟩, un⟩ := existsExistsUniqueCongrAndCongr el w.1 U c u (x.comp U.j) τ ((mk I).comp x) (fun _ => rfl) fun i =>
    (Ideal.Quotient.eq.2 (h i)).symm
  exact ⟨y, ⟨fun f => Ideal.Quotient.eq.1 (a f), d⟩, fun y' e =>
    un y' ⟨fun f => Ideal.Quotient.eq.2 (e.1 f), xIdentity_32 u (powDivisibility_6 w) fun f => e.1 _, e.2⟩⟩
theorem liftIdentity_40 (el : IdealIsAdicCompleteCondition) (hp : p.Prime) (U : PadEtaleLamMvPolynomialMvPowerData p W m) (natDegreeEqQ : Lift p σ) (τ : Fin m → U.S) (h : ∀ i, τ i - U.t i ^ p ∈ idealValuationSubring p U.S) :
    ∃ φ : U.S →+* U.S, Lift p φ ∧ φ.comp U.j = U.j.comp σ ∧ ∀ i, φ (U.t i) = τ i := by
  obtain ⟨y, e⟩ : ∃ y : U.S →+* U.S ⧸ idealValuationSubring p U.S, ∀ f, y f = mk _ (f ^ p) := ⟨⟨⟨⟨fun f => mk _ (f ^ p), by simp⟩, fun a b => by
    simp [mul_pow]⟩, by simp [hp.ne_zero], fun a b => by
      obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp a b
      show mk _ _ = mk _ _ + mk _ _
      rw [← map_add, Ideal.Quotient.eq, e, add_sub_cancel_left, mem_span_singleton]
      try simp only [mul_assoc]
      exact dvd_mul_right _ _⟩, fun _ => rfl⟩
  obtain ⟨φ, ⟨a, b⟩, -⟩ := existsExistsUniqueCongrAndCongr el hp U U.pad.2 (mem_span_singleton_self _) (U.j.comp σ) τ y (fun a => (e _).trans
    (Ideal.Quotient.eq.2 (by simpa using atomBound U.j (natDegreeEqQ a))).symm) fun i => (e _).trans (Ideal.Quotient.eq.2 (h i)).symm
  exact ⟨φ, fun f => Ideal.Quotient.eq.1 ((a f).trans (e f)), b⟩
theorem sumIdentity_465 (dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0) (v : Fin m → MatrixMvPolynomialCondition n R) (i) : ∑ j, a.d i (a.t j) • v j = v i := by
  simp [dt]
theorem sumIdentityMulCommEq_2 (d : KillKillData A) (v : MatrixMvPolynomialCondition n A) : ad H.L A (d ∘ v) = (ad H.L A v).map d := by
  ext; simp [sumIdentity_18, mul_comm]
theorem idealAddSubmonoid_2 {M : Type} [Ring M] {e a b s B C B' C' u v u' v' : M} (ha : a + e * B = B' * e) (hb : b + e * C = C' * e)
    (k1Impl : s + (b * B + e * u) = u' * e + B' * b) (k2Impl : s + (a * C + e * v) = v' * e + C' * a) (h : v - u = B * C - C * B) :
    (v' - u') * e = (B' * C' - C' * B') * e := by
  obtain rfl := eq_sub_of_add_eq ha
  obtain rfl := eq_sub_of_add_eq hb
  obtain rfl := eq_add_of_sub_eq h
  rw [sub_mul, ← sub_eq_iff_eq_add.2 k1Impl, ← sub_eq_iff_eq_add.2 k2Impl]; noncomm_ring
theorem mulIdentity_1142 (E : TwoFamGenSymData H μ A) (z : SubmoduleCondition H μ Λ Z) (d : KillKillData A) : (ex H Z).map d = ad H.L A (d ∘ Z) * ex H Z := by
  have z' : SubmoduleCondition H μ Λ (d ∘ Z) := fun i e => z i fun c => e ((congrArg d c).trans (map_zero d))
  have c : ad H.L A Z * ad H.L A (d ∘ Z) = ad H.L A (d ∘ Z) * ad H.L A Z := by rw [← sub_eq_zero, ← L.mulIdentity_3, E.differentiableOnIdentity z z', L.valueEqZero]
  have i : d (Ring.inverse 2) = 0 := by
    have := congrArg d E.starIdentity
    rw [d.map_one_eq_zero, mul_two, map_add] at this
    rw [← one_mul (d _), ← E.starIdentity, mul_assoc, two_mul, this, mul_zero]
  rw [ex, Matrix.map_add _ (map_add d), Matrix.map_add _ (map_add d), mulOneValuationLe, Matrix.map_smul _ _ fun a => by simp [i], sq,
    PureShimura.FrobeniusLifts.addSubgroupLam.mulEqAdd_6, ← sumIdentityMulCommEq_2, c, ← two_smul A, smul_smul, E.starIdentity, mul_add, mul_add, mul_smul_comm, E.triImpl z' z z, smul_zero, add_zero,
    zero_add, mul_one, one_smul]
theorem subalgebraMembership_3 (E : TwoFamGenSymData H μ A) (z : SubmoduleCondition H μ ⊤ Z) : ex H Z ∈ ChevalleyGroups.G H ⊤ ⊤ := by
  have o : ∀ i, SubmoduleCondition H μ ⊤ (Pi.single i (Z i)) := fun i j e => by
    obtain rfl : j = i := by_contra fun c => e (Pi.single_eq_of_ne c _)
    exact z j (by rwa [Pi.single_eq_same] at e)
  have o' : ∀ i, ex H (Pi.single i (Z i)) ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring A) := fun i => by
    by_cases c : Z i = 0
    · rw [c, Pi.single_zero, TwoFamGenSymData.oneIdentity]; exact one_mem _
    rw [show Pi.single i (Z i) = Z i • (Pi.single i 1 : MatrixMvPolynomialCondition n A) by rw [← Pi.single_smul, smul_eq_mul, mul_one], ex, L.matrixMapSmulEq, smul_pow,
      smul_smul]
    exact ChevalleyGroups.Decompositions.leSupRightMvPolynomialMem (ChevalleyGroups.Decompositions.valueNeZero_39 (ν := μ) (by rw [(z i c).1]; norm_num)) trivial trivial
  have : ∀ s : Finset (Fin n), SubmoduleCondition H μ ⊤ (∑ i ∈ s, Pi.single i (Z i)) ∧ ex H (∑ i ∈ s, Pi.single i (Z i)) ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring A) :=
    fun s => Finset.sum_induction _ (fun v => SubmoduleCondition H μ ⊤ v ∧ ex H v ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring A)) (fun _ _ a b =>
      ⟨submoduleInProof_32.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ (⊤ : ChevalleyGroups.LtImpl l)}) a.1 b.1, E.addEqMul a.1 b.1 ▸ mul_mem a.2 b.2⟩)
      ⟨fun _ e => (e rfl).elim, TwoFamGenSymData.oneIdentity (H := H) (A := A) ▸ one_mem _⟩ fun i _ => ⟨o i, o' i⟩
  exact Finset.univ_sum_single Z ▸ (this _).2
theorem diagonalMulMulZero (r : IsRegular (p : A)) (h : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (derivationSubmodule p H μ A * g)) : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g := fun i j q =>
  (r.pow _).1 (((diagonal_mul _ _ _ _).symm.trans (h i j q)).trans (mul_zero _).symm)
theorem isUnitInProof_118 (E : TwoFamGenSymData H μ A) (h : DerivationSubmoduleDiagonalCondition H Λ g) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g) : IsUnit (renameEqCoeff H (-μ) g) :=
  nonsing_inv_nonsing_inv g (analyticAtGtDet h) ▸ E.existsCharZeroIsAlgClosed.isUnitInProof_24 (isAlgebraicValuation h) (by
    rw [neg_neg]; exact (isUnit_iff_isUnit_det _).1 (E.isUnitInProof_14 (isAlgebraicValuation h) (insertDistinct f (analyticAtGtDet h))))
theorem oneLtLog (E : TwoFamGenSymData H μ A) (P : IsRegularIsAdicCompleteCondition p A) (w : submoduleInProof_38 p H μ ⊤ G) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ G) :
    ∃ Z u, SubmoduleCondition H (-μ) ⊤ Z ∧ DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) u ∧ CommuteIsHomogeneousCondition φ G (derivationSubmodule p H μ A * u) (ex H Z) := by
  obtain ⟨k, g, k1Impl, k2Impl, g1, g2, c⟩ := E.expLen P φ w (by
    obtain ⟨g, h, rfl⟩ := w
    exact derivationSubmoduleEqDet (p := p) (g := g) ▸ (isUnit_iff_isUnit_det _).1 (isUnitInProof_118 E h (diagonalMulMulZero P.1 f)))
  obtain ⟨Z, ⟨z, z1Impl⟩, -⟩ := E.existsCharZeroIsAlgClosed.factorialBound k1Impl (isUnitInProof_118 E k1Impl k2Impl)
  have hm := subMembership.2 ⟨addMemIsUnitNonsingInvIff k1Impl (E.existsCharZeroIsAlgClosed.submoduleIsUnitIffIsUnitDet z), mulEqSubmodule k2Impl (neg_neg μ ▸ (subDotProductDvdZero (c := 0) P z).1), z1Impl⟩
  have e : k * ex H Z * ex H (-Z) = k := by rw [mul_assoc, mul_eq_one_comm.1 (E.existsCharZeroIsAlgClosed.unfoldExpNegEq z), mul_one]
  generalize k * ex H Z = v at hm e
  rw [CommuteIsHomogeneousCondition] at c
  refine ⟨_, _, negNeZeroPowIdentity z, addMemIsUnitNonsingInvIff (isAlgebraicValuation (aevalIdentity_7 hm φ)) (addMemIsUnitNonsingInvIff (subMembership.2 ⟨g1, diagonalMulMulZero P.1 (aIdentityAddMem k2Impl (analyticAtGtDet k1Impl).isRegular (c ▸ mulEqSubmodule (kerRange k2Impl φ) f)),
    g2⟩) hm), ?_⟩
  rw [CommuteIsHomogeneousCondition, ← mul_assoc, ← derivationSubmoduleIdentity_5 (isAlgebraicValuation (aevalIdentity_7 hm φ)), mul_assoc, mul_assoc, mul_assoc g, e, ← mul_assoc _ g, c, ← e, Matrix.map_mul,
    mul_assoc, nonsing_inv_mul_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 hm φ))]
def natDegreeNeEval_2 (a : HasDerivAtCondition n m R) (x : R →+* A) (d : Fin m → KillKillData A) (φ : A →+* A) (G : FlipCondition n A) : HasDerivAtCondition n m A :=
  ⟨fun i => x (a.t i), d, fun i => x ∘ a.A i, φ, G⟩
theorem submoduleSubmonoidEnd.pull (K : submoduleSubmonoidEnd p H μ) (ok : a.SubringLamCondition p H μ Λ) (P : IsRegularIsAdicCompleteCondition p A) (natDegreeEqQ : Lift p φ) (etaleLam : Et p fun i => x (a.t i)) {d : Fin m → KillKillData A}
    (dt : ∀ i j, d i (x (a.t j)) = if i = j then 1 else 0) (f : repEqZero p H a φ x G) : (natDegreeNeEval_2 a x d φ G).SubringLamCondition p H μ Λ := by
  have := P.2
  have h : ∀ i f, d i (x f) = x (a.d i f) := fun i f => by
    rw [(valuationBound_17 ok).differentialEqAevalAeval (mem_span_singleton_self (p : A)) (d i) f]; simp [dt]
  refine ⟨⟨P, natDegreeEqQ⟩, etaleLam, dt, fun i c e => ok.sub i c fun z => e ((congrArg x z).trans (map_zero x)), fun i j c => ?_,
    ok.flipCondition.imp fun e u => ?_, fun i => ?_, (K.wn ok P natDegreeEqQ f).1⟩
  · show d i (x _) - d j (x _) = (ad H.L A (x ∘ _) *ᵥ (x ∘ _)) c
    rw [h, h, ← map_sub, ok.evalEqZero_7, algebraMapIdentity_2, ringHomMapMulVecEq]; rfl
  · have := u.map x
    rw [RingHom.map_det] at this; exact this
  · rw [← sumIdentity_465 (a := natDegreeNeEval_2 a x d φ G) dt (natDegreeNeEval_2 a x d φ G).A i]; exact (K.wn ok P natDegreeEqQ f).2 _
variable (H) in
def germFilter (a : HasDerivAtCondition n m R) (Z : MatrixMvPolynomialCondition n R) (G : FlipCondition n R) : HasDerivAtCondition n m R := ⟨a.t, a.d, fun i => ex H Z *ᵥ a.A i + a.d i ∘ Z, a.φ, G⟩
theorem expLen {a : HasDerivAtCondition n m A} (E : TwoFamGenSymData H μ A) (ok : a.SubringLamCondition p H μ ⊤) (z : SubmoduleCondition H (-μ) ⊤ Z) (w : submoduleInProof_38 p H μ ⊤ G) (c : CommuteIsHomogeneousCondition a.φ a.G G (ex H Z)) :
    (germFilter H a Z G).SubringLamCondition p H μ ⊤ ∧ ∀ d, MvPowerSeriesLiftCondition H a (germFilter H a Z G) d (.id A) (.id A) (ex H Z) := by
  have := ok.pad.1.2
  have u := E.existsCharZeroIsAlgClosed.unfoldExpNegEq z
  have h : ∀ i, (ex H Z).map (a.d i) + ex H Z * ad H.L A (a.A i) = ad H.L A ((germFilter H a Z G).A i) * ex H Z := fun i => by
    rw [mulIdentity_1142 E.existsCharZeroIsAlgClosed z, (E.existsCharZeroIsAlgClosed.submoduleIsUnitIffIsUnitDet z).1.2, ← add_mul, ← L.addIdentity_2, add_comm]; rfl
  have fl : ∀ (x : A →+* A) d, MvPowerSeriesLiftCondition H a (germFilter H a Z G) d x x ((ex H Z).map x) := fun x =>
    (valuationBound_17 ok).flat_map (η := .id A) (mem_span_singleton_self (p : A)) fun i => by
      show _ + _ * ad _ _ (∑ j, a.d i (a.t j) • a.A j) = ad _ _ (∑ j, a.d i (a.t j) • (germFilter H a Z G).A j) * _
      rw [sumIdentity_465 ok.dt, sumIdentity_465 ok.dt, h]
  have cm : ∀ i j, ((ex H Z).map (a.d i)).map (a.d j) = ((ex H Z).map (a.d j)).map (a.d i) := fun i j => Matrix.ext fun b c =>
    sub_eq_zero.1 (((valuationBound_17 ok).differentialEqAevalAeval (x := .id A) (mem_span_singleton_self (p : A)) ⁅a.d j, a.d i⁆ _).trans (by
      simp [Derivation.commutator_apply, ok.dt, apply_ite (a.d _)]))
  have integrableGt : ∀ i j, a.d i ∘ (germFilter H a Z G).A j - a.d j ∘ (germFilter H a Z G).A i = ad H.L A ((germFilter H a Z G).A i) *ᵥ (germFilter H a Z G).A j := fun i j => by
    have k := fun i j => congrArg (·.map (a.d j)) (h i)
    simp only [Matrix.map_add _ (map_add (a.d _)), PureShimura.FrobeniusLifts.addSubgroupLam.mulEqAdd_6] at k
    refine E.inj ((E.existsCharZeroIsAlgClosed.submoduleIsUnitIffIsUnitDet z).1.1.mul_right_cancel ?_)
    rw [L.subIdentity, sumIdentityMulCommEq_2, sumIdentityMulCommEq_2, L.mulIdentity_3]
    exact idealAddSubmonoid_2 (h i) (h j) (k i j) (cm j i ▸ k j i) (by
      rw [← sumIdentityMulCommEq_2, ← sumIdentityMulCommEq_2, ← L.subIdentity, ← L.mulIdentity_3]; exact congrArg _ (funext (ok.evalEqZero_7 i j)))
  have flipCondition : ∀ i c, H.wt c ⬝ᵥ μ = -1 → (germFilter H a Z G).A i c = a.A i c := fun i c q => by
    show (ex H Z *ᵥ a.A i) c + a.d i (Z c) = _
    rw [show Z c = 0 from by_contra fun e => by
      have := (z c e).1
      rw [dotProduct_neg] at this; omega, map_zero, add_zero, ← add_sub_cancel 1 (ex H Z), add_mulVec, one_mulVec, Pi.add_apply,
      add_eq_left]
    refine Finset.sum_eq_zero (s := .univ) (f := fun j => (ex H Z - 1) c j * a.A i j) fun j _ =>
      mul_eq_zero_of_left (zero_dvd_iff.1 ((subDotProductDvdZero ok.pad.1 z).2 c j ?_)) _
    have := abs_le.1 (E.w j)
    rw [dotProduct_neg, dotProduct_neg]; omega
  refine ⟨⟨ok.pad, ok.etaleLam, ok.dt, fun _ _ _ => trivial, fun i j => congrFun (integrableGt i j), ok.flipCondition.imp fun e q => by
    simpa only [fun i j => flipCondition i (e j).1 (e j).2.1] using q, fun i => ?_, w⟩, fl _⟩
  have := flatInProof_2 (nonsingInvMulMulNonsingInv (g := ex H Z) (fl (.id A) _) u) (flatInProof_2 (flatStarIdentity ok i) (fl a.φ _))
  rw [← show _ = _ from c, mul_assoc, mul_eq_one_comm.1 u, mul_one] at this
  rw [← sumIdentity_465 ok.dt (germFilter H a Z G).A i]; exact this

namespace submoduleSubmonoidEnd
variable (K : submoduleSubmonoidEnd p H μ) (ok : a.SubringLamCondition p H μ ⊤)
include K ok
theorem iffPairIdentityAevalIdentity (I : subringInProof_21 p H μ σ k a U) (z : U.S →+* A) (P : IsRegularIsAdicCompleteCondition p A) (natDegreeEqQ : Lift p φ) (f : repEqZero p H a φ (z.comp I.x) G) :
    AddSubgroupMonoEqZeroOfNegEqZeroOf H μ G ↔ z.comp I.c.φ = φ.comp z := by
  have := P.2
  obtain ⟨⟨e1, -⟩, e2, -, G₀, pairIdentity, c⟩ := I.fr
  obtain ⟨o, -, u, u1, -, primrecGtUnpair⟩ := I.ok
  have g0Impl : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (G₀.map z) := by
    have d := analyticAtGtDet (aevalIdentity_7 (coeffGt e1) I.c.φ)
    rw [← nonsing_inv_mul_cancel_left _ G₀ d, ← show _ = _ from c, primrecGtUnpair]
    exact kerRange (mulEqSubmodule (insertDistinct (kerRange e2 _) d) (mulEqSubmodule (mulEqSubmodule (diagonalInProof _) (subMembership.1 u1).2.1) e2)) z
  refine ⟨fun h => ?_, fun e => (K.existsPadOneMul ok P natDegreeEqQ _).unique (matrixMapMul_3 pairIdentity z e.symm) f ▸ g0Impl⟩
  have r := isRegularDet P.1 ((K.valuationLtOne P).mvPolynomialInProof_273 (comapIdentity_4 (K.wn ok U.pad o.pad.2 pairIdentity).1 z))
  have minpolyIdentity := spanInProof_3 (x := z) natDegreeEqQ o.pad.2
  obtain ⟨Y, t, -⟩ := K.existsValuationBoundX ok P (x := (z.comp I.c.φ).comp I.x) (x' := (φ.comp z).comp I.x) fun f => minpolyIdentity _
  obtain ⟨ContainsSpecialLinearPtsCondition, t0, rfl⟩ := pairIdentity
  obtain rfl : Y * (ContainsSpecialLinearPtsCondition * a.G.map I.x).map z = G := (K.existsPadOneMul ok P natDegreeEqQ _).unique ⟨_, K.castGtDistinct ok P (elimMono_2 z (atomBound z) t0) t, by
    rw [Matrix.map_mul, mul_assoc]; rfl⟩ f
  have q := K.idealIdentity (Z := 0) ok P (fun _ e => (e rfl).elim) ((z.comp I.c.φ).comp I.x)
  simp only [smul_zero, TwoFamGenSymData.oneIdentity, mul_one] at q
  have q := q.unique ⟨t.1, Y, t, aIdentityAddMem g0Impl r h⟩ ⟨(K.subSelfZeroMem_2 ok P _).1, 1, K.subSelfZeroMem_2 ok P _, diagonalInProof _⟩
  exact (Et.ext o.etaleLam (mem_span_singleton_self _) minpolyIdentity fun i => by
    rw [(I.matrixInProof_30 i).2, ← (I.matrixInProof_30 i).1]; exact RingHom.congr_fun q _).symm
variable (el : IdealIsAdicCompleteCondition) (mvPolynomialSubring : IsHausdorffCondition) (w : valuationSubringInProof_5 p W) (natDegreeEqQ : Lift p σ)
include el mvPolynomialSubring w natDegreeEqQ
theorem xIdentity_77 (x : R →+* U.S) (matrixInProof_30 : ∀ i, x (a.t i) = U.t i) (u : IsUnit (coeffEqSum H μ (a.G.map x))) :
    ∃ I : subringInProof_21 p H μ σ 0 a U, I.x = x := by
  have P := U.pad
  have E := K.valuationLtOne P
  have := P.2
  obtain ⟨g, g1, g2⟩ := comapIdentity_4 ok.wn x
  obtain ⟨Z, ⟨z, z1Impl⟩, -⟩ := E.factorialBound (isAlgebraicValuation g1) (E.isUnitInProof_24 g1 (by rwa [g2, derivationSubmoduleEqDet] at u))
  obtain ⟨x', ⟨minpolyIdentity, Y, t, y1Impl⟩, -⟩ := K.idealIdentity ok P z (x.comp a.φ)
  obtain ⟨φ, f1, f2, f3Impl⟩ := liftIdentity_40 el K.hp U natDegreeEqQ (fun i => x' (a.t i)) fun i => by
    simpa [matrixInProof_30] using add_mem (minpolyIdentity (a.t i)) (Ideal.mem_comap.1 (atomBound x (ok.pad.2 (a.t i))))
  obtain rfl : φ.comp x = x' := Et.ext ok.etaleLam (mem_span_singleton_self (p : U.S)) (fun f => by
    simpa using sub_mem (spanInProof_3 (x := x) f1 ok.pad.2 f) (minpolyIdentity f)) fun i => (congrArg φ (matrixInProof_30 i)).trans (f3Impl i)
  have f : repEqZero p H a φ x (Y * a.G.map x) := ⟨Y, t, rfl⟩
  have subgroupInProof_16 : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (Y * a.G.map x) := aIdentityAddMem z1Impl (analyticAtGtDet (addMemIsUnitNonsingInvIff (isAlgebraicValuation g1) (E.submoduleIsUnitIffIsUnitDet z))).isRegular (by
    rw [g2, mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet g1), E.derivationSubmoduleIdentity_2 z, ← mul_assoc]; exact mulEqSubmodule y1Impl (diagonalInProof _))
  obtain ⟨Z, v, z, v1, c⟩ := oneLtLog (φ := φ) E P (K.wn ok P f1 f).1 subgroupInProof_16
  obtain ⟨-, d, hd, -⟩ := mvPolynomialSubring p W m U w
  obtain ⟨o, fl⟩ := expLen E (K.pull ok P f1 ((funext matrixInProof_30).symm ▸ idealQuotient_15 el w U) (fun i j => (matrixInProof_30 j).symm ▸ (hd i).2 j) f) z
    ⟨_, (subMembership.1 v1).1, rfl⟩ c
  exact ⟨⟨x, _, ex H Z, fun i => ⟨matrixInProof_30 i, matrixInProof_30 i⟩, ⟨o, f2, v, v1, fun _ _ => mem_span_singleton.2 ((pow_zero (p : U.S)).symm ▸ one_dvd _),
    rfl⟩, ⟨(E.existsCharZeroIsAlgClosed.submoduleIsUnitIffIsUnitDet z).1, fun _ _ s => E.expIdentity_6 s Z ▸ subalgebraMembership_3 (E.existsCharZeroIsAlgClosed.map s) fun i e => z i fun q =>
      e ((congrArg s q).trans (map_zero s))⟩, neg_neg μ ▸ (subDotProductDvdZero (c := 0) P z).1, fl, _, f, c⟩, rfl⟩
omit ok in
theorem existsPadPairIdentity (I : subringInProof_21 p H μ σ k a U) (V : PadEtaleLamMvPolynomialMvPowerData p W m) (π : U.S →+* V.S) (h : MvPolynomialIsHomogeneousCondition U V π) : ∃ I', I.SubalgebraAbsoluteValueCondition I' π := by
  have := V.pad.2
  obtain ⟨⟨e1, e0⟩, e2, fl, G₀, pairIdentity, c⟩ := I.fr
  obtain ⟨o, -, u, u1, u0, primrecGtUnpair⟩ := I.ok
  have matrixInProof_30 := fun i => (congrArg π (I.matrixInProof_30 i).2).trans (h.2 i)
  obtain ⟨φ, f1, f2, f3Impl⟩ := liftIdentity_40 el K.hp V natDegreeEqQ (fun i => π (I.c.φ (I.c.t i))) fun i => by
    simpa [matrixInProof_30] using atomBound π (o.pad.2 (I.c.t i))
  have e : φ.comp π = π.comp I.c.φ := Et.ext o.etaleLam (mem_span_singleton_self _) (spanInProof_3 f1 o.pad.2) fun i =>
    (congrArg φ (matrixInProof_30 i)).trans (f3Impl i)
  obtain ⟨-, d, hd, -⟩ := mvPolynomialSubring p W m V w
  have elimCardEquiv : ∀ δ, MvPowerSeriesLiftCondition H a I.c δ (π.comp I.x) π (I.e.map π) := fun δ => nonsingInvMulMulNonsingInv ((valuationBound_17 o).flat_map (mem_span_singleton_self (p : V.S))
    (fun i => nonsingInvMulMulNonsingInv (fl _) (nonsing_inv_mul _ (analyticAtGtDet (coeffGt e1)))) δ) (by
      rw [← Matrix.map_mul, mul_nonsing_inv _ (analyticAtGtDet (coeffGt e1)), Matrix.map_one _ (map_zero π) (map_one π)])
  exact ⟨⟨π.comp I.x, natDegreeNeEval_2 I.c π d φ (I.c.G.map π), I.e.map π, fun i => ⟨(congrArg π (I.matrixInProof_30 i).1).trans (h.2 i), matrixInProof_30 i⟩,
    ⟨K.pull o V.pad f1 ((funext matrixInProof_30).symm ▸ idealQuotient_15 el w V) (fun i j => (matrixInProof_30 j).symm ▸ (hd i).2 j) (K.oneMulInProof_2 o V.pad e), f2, _, aevalIdentity_7 u1 π,
      matrixMapOne_2 u0 π, show I.c.G.map π = _ by rw [primrecGtUnpair, Matrix.map_mul, derivationSubmoduleIdentity]⟩, ⟨(aevalIdentity_7 (coeffGt e1) π).1, fun F _ s => e0 F (s.comp π)⟩,
    kerRange e2 π, elimCardEquiv, _, matrixMapMul_3 pairIdentity π e, mvPolynomialInProof_41 c π e⟩, h, rfl, rfl, e, rfl, fun _ => rfl⟩
end submoduleSubmonoidEnd
theorem subringEqRingHom (el : IdealIsAdicCompleteCondition) (mvPolynomialSubring : IsHausdorffCondition) : IsUnitSubringCondition := subfieldImp fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ e _ _ w natDegreeEqQ => by
  subst e
  exact ⟨K.xIdentity_77 ok el mvPolynomialSubring w natDegreeEqQ, fun _ I => ⟨K.existsPadPairIdentity el mvPolynomialSubring w natDegreeEqQ I, fun _ _ _ z _ => K.iffPairIdentityAevalIdentity ok I z⟩⟩

end PureShimura.PadicEtaleCharts.IsOpenConvexCondition
