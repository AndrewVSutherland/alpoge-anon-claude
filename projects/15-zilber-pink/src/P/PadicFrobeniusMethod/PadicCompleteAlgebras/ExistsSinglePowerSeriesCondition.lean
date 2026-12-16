import P.PadicFrobeniusMethod.PadicCompleteAlgebras.ToLocDvdOfEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices
open Lie (IsUnitCondition)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
open MvPowerSeries (C X constantCoeff)
variable {p m n l N : ℕ} {R S A B W O T : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] [CommRing O] [CommRing T]
  {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ}

def coneInProof_6 : Prop := SubgroupTopCondition_2 fun {_ _ p _} e _ => ∀ (A : Type) [CommRing A], (∀ n : ℕ, n.Coprime p → IsUnit (n : A)) →
  ∀ Λ, ∀ g ∈ ChevalleyGroups.G e.H Λ (⊤ : Subring A), IsUnitCondition e.H.L g
theorem unitsEqMul (rel : ChevalleyGroups.MvPolynomialCardCondition) : coneInProof_6 := fun _ _ g _ => (rel _ _ g.H g.hH.1).imp fun c h => ⟨h.1, fun p _ e u l A _ k Λ s m => by
  subst u
  exact ((h.2 Λ A ⊤ ((k _ ((mvPolynomialIsHomogeneous.coprime_iff_not_dvd.2 fun d => l.not_ge (mvPolynomialIsHomogeneous.dvd_factorial.1 d)).symm)).exists_left_inv.imp
    fun _ b => ⟨trivial, b⟩)).2.1 s m).1⟩
theorem algebIdentityImpGt : SubgroupTopCondition_2 fun {_ _ p _} e _ => ∀ (A : Type) [CommRing A], IsRegularIsAdicCompleteCondition p A → FrobeniusMatrices.TwoFamGenSymData e.H e.μ A := fun _ _ g _ =>
  (algebIdentity g.hH.1).imp fun c h => ⟨h.1, fun p _ e u l A _ k => by
    subst u
    exact (h.2 p _ mvPolynomialIsHomogeneous l (singleEqAdd e.tosubmoduleInProof_7)).2 A _ k.2 (Ideal.mem_span_singleton_self _)⟩
theorem submoduleEqM (el : IdealIsAdicCompleteCondition) (q : p.Prime) (h : IsRegularIsAdicCompleteCondition p S) {η : R →+* S} (etaleLam : EtaleIdealCondition p η) {I : Ideal B} (c : IsAdicComplete I B) (k : (p : B) ∈ I)
    {y y' : S →+* B} (u : ∀ s, y s - y' s ∈ I) (v : y.comp η = y'.comp η) : y = y' :=
  (el p R S B η q h etaleLam I c k _ ((mk I).comp y') rfl).unique ⟨RingHom.ext fun s => Ideal.Quotient.eq.2 (u s), v⟩ ⟨rfl, rfl⟩
theorem mulEqPow_9 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (u : ∀ Λ, ∀ g ∈ ChevalleyGroups.G H Λ (⊤ : Subring W), IsUnitCondition H.L g) {σ : W →+* W} {x} (h : x ∈ PeriodPairMatrixPrimData p H μ σ N) :
    ∃ x', x * x' = (p : W) ^ (4 * N) • 1 := by
  obtain ⟨ν, g, a, b, rfl⟩ := h
  refine ⟨g⁻¹ * sumSubDistribSubEqAddNegGt p H (-μ) N (-ν) W, ?_⟩
  rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnitDet (u _ _ a.1).1), sumSubDistribSubEqAddNegGt, sumSubDistribSubEqAddNegGt, diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul]
  refine congrArg _ (funext fun i => ?_)
  have a := abs_le.1 (w i)
  have b := abs_le.1 (b i)
  simp only [dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul, Pi.smul_apply, mul_one, ← pow_add]
  obtain h | h | h : H.wt i ⬝ᵥ μ = -1 ∨ H.wt i ⬝ᵥ μ = 0 ∨ H.wt i ⬝ᵥ μ = 1 := by omega
  all_goals rw [h]; congr 1; omega
theorem isUnitInProof_34 (h : IsRegularIsAdicCompleteCondition p A) (k : (idealValuationSubring p A).IsMaximal) (k' : idealValuationSubring p B ≠ ⊤) (f : A →+* B) {g : FlipCondition n A} (u : IsUnit (g.map f)) : IsUnit g :=
  (isUnit_iff_isUnit_det g).2 (isUnitInProof_3 h k fun d => k' (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 (f.map_det g ▸ mapDvdIsSaturatedDvd f d)) (isUnitDet u)))
theorem isUnitEqMul_5 (w : valuationSubringInProof_5 p W) (h : IsRegularIsAdicCompleteCondition p T) (k : idealValuationSubring p T ≠ ⊤) (j : W →+* A) (z : A →+* T) {x x' y : FlipCondition n W} {a b ε : FlipCondition n A} {g : FlipCondition n T}
    (i : x * x' = (p : W) ^ N • 1) (arithmeticActionDistBound : IsUnit a) (ub : IsUnit b) (isUnitInProof_125 : IsUnit ε) (inlInrSubmodule : IsUnit g)
    (e : (b * y.map j * ε).map z = g * (a * x.map j * ε).map z) :
    ∃ c, IsUnit c ∧ b * y.map j * ε = c * (a * x.map j * ε) ∧ c.map z = g := by
  have s := isSaturated_4 w.2.2.1 k (z.comp j)
  have va : IsUnit (a.map z) := arithmeticActionDistBound.map z.mapMatrix
  have vb : IsUnit (b.map z) := ub.map z.mapMatrix
  simp only [Matrix.map_mul, ← mul_assoc] at e
  replace e : y.map (z.comp j) = (b.map z)⁻¹ * g * a.map z * x.map (z.comp j) := vb.mul_left_cancel
    (((isUnitInProof_125.map z.mapMatrix).mul_right_cancel e).trans (by
      simp only [mul_assoc]; exact (mul_nonsing_inv_cancel_left _ _ (isUnitDet vb)).symm))
  have e' : (y * x').map (z.comp j) = (p : T) ^ N • ((b.map z)⁻¹ * g * a.map z) := by
    rw [Matrix.map_mul, e, mul_assoc, ← Matrix.map_mul, i, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
      mul_smul_comm, mul_one, map_pow, map_natCast]
  choose c hc using fun r t => powDvdA s h.1 N _ ⟨_, congrFun₂ e' r t⟩
  have q : (of c).map (z.comp j) = (b.map z)⁻¹ * g * a.map z := Matrix.ext fun r t => (h.1.pow N).1 (Eq.trans (by
    simp [hc]) (congrFun₂ e' r t))
  obtain rfl : y = of c * x := Matrix.map_injective (injectiveInProof_19 s w.2.1 h.1) (e.trans (by rw [← q]; exact Matrix.map_mul.symm))
  refine ⟨b * (of c).map j * a⁻¹, (ub.mul ((isUnitInProof_34 w.2.1 w.2.2.1 k _ (q ▸ ((isUnit_nonsing_inv_iff.2 vb).mul inlInrSubmodule).mul va)).map
    j.mapMatrix)).mul (isUnit_nonsing_inv_iff.2 arithmeticActionDistBound), ?_, ?_⟩
  · simp only [Matrix.map_mul, mul_assoc, nonsing_inv_mul_cancel_left _ _ (isUnitDet arithmeticActionDistBound)]
  · rw [Matrix.map_mul, Matrix.map_mul, evalIff_3 (isUnitDet arithmeticActionDistBound), show ((of c).map j).map z = _ from q, mul_assoc _ g,
      mul_nonsing_inv_cancel_left _ _ (isUnitDet vb), mul_nonsing_inv_cancel_right _ _ (isUnitDet va)]
theorem mulIdentity_301 {V : PadEtaleLamMvPolynomialMvPowerData p W m} (ρ : V.S →+* A) (π : R →+* V.S) (g : FlipCondition n V.S) (x : FlipCondition n W) (ε : FlipCondition n R) :
    (g * x.map V.j * ε.map π).map ρ = g.map ρ * x.map (ρ.comp V.j) * ε.map (ρ.comp π) := by
  rw [Matrix.map_mul, Matrix.map_mul]; rfl
theorem isSaturatedMvPowerSeries {f : A →+* B} (s : IsSaturatedImpl p f) : IsSaturatedImpl p (MvPowerSeries.map (σ := Fin m) f) := fun a ⟨b, h⟩ => by
  have k : ∀ (A : Type) [CommRing A] (b : PadicFrobenius.SubmoduleSystemMatrixCondition m A) d, MvPowerSeries.coeff d ((p : PadicFrobenius.SubmoduleSystemMatrixCondition m A) * b) = (p : A) * MvPowerSeries.coeff d b :=
    fun A _ b d => by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  choose c hc using fun d => s (MvPowerSeries.coeff d a) ⟨_, (congrArg (MvPowerSeries.coeff d) h).trans (k B b d)⟩
  exact ⟨c, MvPowerSeries.ext fun d => (hc d).trans (k A c d).symm⟩
theorem constantCoeffDivisibility_2 (s : PadicFrobenius.SubmoduleSystemMatrixCondition 1 A) : (X 0 : PadicFrobenius.SubmoduleSystemMatrixCondition 1 A) ∣ s - C (constantCoeff s) := MvPowerSeries.X_dvd_iff.2 fun d h => by
  obtain rfl : d = 0 := Finsupp.ext fun i => Subsingleton.elim 0 i ▸ h
  simp

variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} [Fact p.Prime] {e : padicAlgCl D 𝒞 p}
theorem ringHomInProof_2 {j : e.W →+* O} {φ} (h : ExpExpSymCondition e j φ) : PrimeAlgebraicNumbersCondition p φ φ (RingHom.id O) := ⟨h.1, h.2.2.2, h.2.1, rfl, ringHomInProof⟩
def MatrixAnalyticOnNhdCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => SubmonoidEndCondition e fun {M} a O _ j φ => ∀ N x G, ∀ a₁ ∈ e.𝒜 M, ∀ a₂ ∈ e.𝒜 M, ∀ κ₁ ∈ existsSingle D p 3, ∀ κ₂ ∈ existsSingle D p 3,
  ∀ x₁ x₂ Γ (g : FlipCondition e.s.N O), MatrixLiftCondition e a φ x G → IsUnit (coeffEqSum e.H e.μ G) → IsUnit g → matrixPowerSeries e N a a₁ κ₁ j x x₁ Γ →
    matrixPowerSeries e N a a₂ κ₂ j x x₂ (g * Γ) → matrixPowerSeries e 0 a₁ a₂ (κ₂ * κ₁⁻¹) j x₁ x₂ g
theorem aevalIdentity (w : SubringCountableCondition) (zMod_11 : NontrivialIsSaturatedCondition) (mvPolynomialSubring : IsHausdorffCondition) (toAffinePoint : PrimeMatrixCondition) (unitsEqMul : coneInProof_6) (psImpl : InjectiveCondition) (pr : IsMaximalCondition) (tj : RingHomIsUnitCondition) (st : NormedAddCommGroupNormedSpace_12) (mapDomainEqDegree : submoduleInProof_47) : MatrixAnalyticOnNhdCondition :=
  submoduleAbsLeGt unitsEqMul <| submoduleAbsLeGt psImpl <| submoduleAbsLeGt pr <| submoduleAbsLeGt tj <| submoduleAbsLeGt st <| submoduleAbsLeGt mapDomainEqDegree <| langSilvermanConjectureCanonical fun D 𝒞 p _ e _ h3 _ mapDomainEqDegree _ st _ tj _ pr _ psImpl _ unitsEqMul M countableMvPolynomial a m O _ j φ o N x G
    a₁ m₁ a₂ m₂ κ₁ k₁ κ₂ k₂ x₁ x₂ Γ g F h inlInrSubmodule P₁ P₂ => by
  have k := valuationSubringInProof_3 w e.toLoc
  obtain ⟨J, φ₀, I, T, _, ψ, i, z, l, nb, u, e1, e2⟩ := tj M countableMvPolynomial a m O j φ x G (4 * N + 1) (ringHomInProof_2 o)
    (pr M countableMvPolynomial a m a₁ m₁ N κ₁ O j x x₁ Γ o.1 o.2.2.2 P₁) F h
  have Q₁ := ((psImpl _ N a m a₁ m₁ κ₁ O j x x₁ Γ).2 P₁).1 T i
  have Q₂ := ((psImpl _ N a m a₂ m₂ κ₂ O j x x₂ _).2 P₂).1 T i
  rw [e1, e2] at Q₁ Q₂
  obtain ⟨T₁, _, ψ₁, i₁, n₁, l₁, V₁, w₁, π₁, y₁, g₁, u₁, ⟨-, -, h₁, a1, F₁⟩, b1Impl, b2Impl, b3Impl⟩ :=
    st N M countableMvPolynomial a m J φ₀ I l nb a₁ m₁ κ₁ k₁ T ψ z _ _ u.self Q₁
  obtain ⟨T₂, _, ψ₂, i₂, n₂, -, V₂, w₂, π₂, y₂, g₂, lamSubmodule, ⟨-, -, h₂, a2, F₂⟩, c1, c2, c3Impl⟩ :=
    st N M countableMvPolynomial a m J φ₀ I l nb a₂ m₂ κ₂ k₂ T₁ ψ₁ (i₁.comp z) _ _ u₁.self (((psImpl _ N a m a₂ m₂ κ₂ T _ _ _ _).2 Q₂).1 T₁ i₁)
  obtain ⟨Y, ρ₁, ρ₂, r1, r2, addBound, zMod_4⟩ := prodIdentity_2 k toAffinePoint mvPolynomialSubring h₁ h₂
  obtain ⟨v, s1, rfl⟩ := zMod_4 T₂ (i₂.comp w₁) w₂ lamSubmodule.1.2 (by rw [c1, ← b1Impl]; rfl)
  obtain ⟨n', q⟩ := mulEqPow_9 (singleEqAdd e.tosubmoduleInProof_7) (unitsEqMul _ fun _ => isUnitInProof_18 k.2.1.2) l₁
  replace F₁ := F₁.pull w zMod_11 mvPolynomialSubring r1
  replace F₂ := F₂.pull w zMod_11 mvPolynomialSubring r2
  have d1 := mulIdentity_301 ρ₁ π₁ g₁ n₁ I.e
  have d2 := mulIdentity_301 ρ₂ π₂ g₂ n₂ I.e
  rw [r1.1] at d1
  rw [r2.1, addBound] at d2
  obtain ⟨c, ofNatCond, ofNatCond_2, dvdRflAlg⟩ := isUnitEqMul_5 k lamSubmodule.1 lamSubmodule.2.1.ne_top Y.j v (y := n₂) q (a1.1.map ρ₁.mapMatrix) (a2.1.map ρ₂.mapMatrix)
    (I.fr.1.1.1.map (ρ₁.comp π₁).mapMatrix) (inlInrSubmodule.map (i₂.comp (i₁.comp i)).mapMatrix) ((congrArg (Matrix.map · v) d2).symm.trans
      (c3Impl.trans ((Matrix.map_mul (f := i₂.comp (i₁.comp i))).trans (congrArg _ ((congrArg (Matrix.map · i₂) b3Impl).symm.trans
        ((congrArg (fun f : _ →+* T₂ => Matrix.map _ f) s1).symm.trans (congrArg (Matrix.map · v) d1)))))))
  rw [d2.trans (ofNatCond_2.trans (congrArg _ d1.symm)), ← RingHom.comp_assoc, addBound] at F₂
  have := ((psImpl _ 0 a₁ m₁ a₂ m₂ _ _ _ _ _ _).2 (mapDomainEqDegree M countableMvPolynomial a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ Y _ _ _ _ c ofNatCond F₁ F₂)).1 T₂ v
  rw [dvdRflAlg, ← r2.jjImpl, ← h₂.jjImpl, c1, ← RingHom.comp_assoc y₁, s1, RingHom.comp_assoc y₁, b2Impl, ← RingHom.comp_assoc y₂, c2,
    RingHom.comp_assoc J.j, RingHom.comp_assoc J.j, ← e2] at this
  exact ((psImpl _ 0 a₁ m₁ a₂ m₂ _ O j x₁ x₂ g).1 T₂ _).2.2 ((ringHomInProof_2 o).inrBound ((u.comp u₁).comp lamSubmodule)) lamSubmodule.1.1 this

def ExistsSinglePowerSeriesCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => SubmonoidEndCondition e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ existsSingle D p 3,
  ∀ (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ,
    φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → MatrixLiftCondition e a φ' x G → MatrixLiftCondition e a' φ' x' G' → IsUnit (coeffEqSum e.H e.μ G) →
    CommuteIsHomogeneousCondition φ' G G' Γ → AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ Γ → matrixPowerSeries e N a a' κ j (PowerSeries.constantCoeff.comp x) (PowerSeries.constantCoeff.comp x')
      (Γ.map PowerSeries.constantCoeff) → matrixPowerSeries e N a a' κ (PowerSeries.C.comp j) x x' Γ
theorem toEToP (w : SubringCountableCondition) (el : IdealIsAdicCompleteCondition) (mvPolynomialSubring : IsHausdorffCondition) (sr : PrimeLiftCondition) (matrixMulVec : DerivationConditionMCondition) (distIdentity_6 : IsAlgClosedCharZeroCondition_4) (matrixInProof_23 : MatrixLiftCondition_2) (unitsEqMul : coneInProof_6) (psImpl : InjectiveCondition) (pr : IsMaximalCondition) (tj : RingHomIsUnitCondition) (st : NormedAddCommGroupNormedSpace_12)
    (isHomogeneousIdentity : SubgroupEquivMatrixCondition) : ExistsSinglePowerSeriesCondition := submoduleAbsLeGt (toE (toP matrixMulVec)) <| submoduleAbsLeGt (toE (toP distIdentity_6)) <| submoduleAbsLeGt matrixInProof_23 <| submoduleAbsLeGt unitsEqMul <| submoduleAbsLeGt psImpl <| submoduleAbsLeGt pr <| submoduleAbsLeGt tj <| submoduleAbsLeGt st <| submoduleAbsLeGt isHomogeneousIdentity <|
  langSilvermanConjectureCanonical fun D 𝒞 p _ e _ h3 _ isHomogeneousIdentity _ st _ tj _ pr _ psImpl _ unitsEqMul _ matrixInProof_23 _ distIdentity_6 _ matrixMulVec M countableMvPolynomial a m O _ j φ o N a' m' κ k φ' x x' G G' Γ p1 p2 ⟨isLocalizationAway_4, la, f1⟩
    ⟨abcAndLogarithmicRadicalBound_7, lb, f2⟩ h cm singleMembership P => by
  have c0 : PowerSeries.constantCoeff.comp φ' = φ.comp PowerSeries.constantCoeff := RingHom.ext fun s => by
    rw [s.eq_X_mul_shift_add_const]; simp [p1, p2, mvPolynomialIsHomogeneous.ne_zero]
  obtain ⟨J, φ₀, I, T₀, _, matrixInProof_953, i₀, z, l, nb, u₀, e1, e2⟩ := tj M countableMvPolynomial a m O j φ _ _ (4 * N + 1) (ringHomInProof_2 o)
    (pr M countableMvPolynomial a m a' m' N κ O j _ _ _ o.1 o.2.2.2 P) ⟨isLocalizationAway_4, la, ringHomCompAssoc f1 c0⟩
    ((h.map PowerSeries.constantCoeff).imp fun _ u => u.trans (mapDetIsRegularEq _).symm)
  have Q := ((psImpl _ N a m a' m' κ O j _ _ _).2 P).1 T₀ i₀
  rw [e1, e2] at Q
  obtain ⟨T, _, ψ, i, n, ln, V, v, π, y, g, u, ⟨-, -, h₁, a1, F⟩, b1Impl, b2Impl, b3Impl⟩ := st N M countableMvPolynomial a m J φ₀ I l nb a' m' κ k T₀ matrixInProof_953 z _ _ u₀.self Q
  have u' := u₀.comp u
  obtain ⟨⟨χ, finrankEqSubmodule, -⟩, -, pa, -, -, c1, c2, -⟩ := sr p 1 T ψ mvPolynomialIsHomogeneous u.1 u.2.2.1
  let ϑ := (MvPowerSeries.renameEquiv O finOneEquiv.symm).toRingEquiv
  let τ : PowerSeries O →+* PadicFrobenius.SubmoduleSystemMatrixCondition 1 T := (MvPowerSeries.map (i.comp i₀)).comp ϑ.toRingHom
  have t1 : ∀ c, τ (.C c) = C (i (i₀ c)) := fun c => (congrArg (MvPowerSeries.map (i.comp i₀))
    (MvPowerSeries.rename_C finOneEquiv.symm c)).trans (MvPowerSeries.map_C (i.comp i₀) c)
  have t2 : τ .X = X 0 := (congrArg (MvPowerSeries.map (i.comp i₀)) (MvPowerSeries.rename_X finOneEquiv.symm ())).trans
    (MvPowerSeries.map_X (i.comp i₀) _)
  have t3Impl : ∀ s, constantCoeff (τ s) = i (i₀ (PowerSeries.constantCoeff s)) := fun s =>
    congrArg (i.comp i₀) (MvPowerSeries.constantCoeff_rename finOneEquiv.symm s)
  have univPiFinset : τ.comp φ' = χ.comp τ := (RingHom.cancel_right (f := ϑ.symm.toRingHom) ϑ.symm.surjective).1 (by
    have a : ∀ c, ϑ.symm (C c) = PowerSeries.C c := fun c => MvPowerSeries.rename_C finOneEquiv.symm.symm c
    have b : ∀ r, ϑ.symm (X r) = PowerSeries.X := fun r => MvPowerSeries.rename_X finOneEquiv.symm.symm r
    exact ((sr p 1 O φ mvPolynomialIsHomogeneous o.1 o.2.1).2.2.2.2.1 _ _ c1 (C.comp (ψ.comp (i.comp i₀))) (fun _ => X 0 ^ p) fun _ =>
      Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self 0)) _ mvPolynomialIsHomogeneous.pos).unique
      ⟨RingHom.ext fun c => (congrArg (τ.comp φ') (a c)).trans (((congrArg τ (p2 c)).trans (t1 _)).trans
        (congrArg C (DFunLike.congr_fun u'.2.2.2.1 c).symm)), fun r => (congrArg (τ.comp φ') (b r)).trans ((congrArg τ p1).trans (by rw [map_pow, t2]))⟩
      ⟨RingHom.ext fun c => (congrArg (χ.comp τ) (a c)).trans ((congrArg χ (t1 c)).trans (finrankEqSubmodule.2.2.2 _)),
        fun r => (congrArg (χ.comp τ) (b r)).trans ((congrArg χ t2).trans (finrankEqSubmodule.2.2.1 0))⟩)
  have pm : (p : PadicFrobenius.SubmoduleSystemMatrixCondition 1 T) ∈ Ideal.span (insert (p : PadicFrobenius.SubmoduleSystemMatrixCondition 1 T) (Set.range X)) := Ideal.subset_span (Set.mem_insert _ _)
  have x0 : ∀ r, τ (x r) - C (v (π (I.x r))) ∈ Ideal.span (insert (p : PadicFrobenius.SubmoduleSystemMatrixCondition 1 T) (Set.range X)) := fun r => by
    rw [show v (π (I.x r)) = constantCoeff (τ (x r)) from (DFunLike.congr_fun b1Impl _).trans
      ((congrArg i (DFunLike.congr_fun e1 r).symm).trans (t3Impl _).symm)]
    exact Ideal.mem_of_dvd _ (constantCoeffDivisibility_2 _) (Ideal.subset_span (Or.inr ⟨0, rfl⟩))
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := el p _ _ _ _ mvPolynomialIsHomogeneous V.pad V.etaleLam _ c2 pm (MvPolynomial.eval₂Hom (C.comp (v.comp V.j)) fun r => τ (x (a.t r)))
    ((mk _).comp (C.comp v)) (MvPolynomial.ringHom_ext (by simp) fun r => by
      simpa [← F.nb.1.1 r] using (Ideal.Quotient.eq.2 (x0 (a.t r))).symm)
  replace s1 := fun r => Ideal.Quotient.eq.1 (DFunLike.congr_fun s1 r)
  have s3Impl : s.comp V.j = C.comp (v.comp V.j) := RingHom.ext fun c => by simpa using DFunLike.congr_fun s2 (.C c)
  have s4Impl : ∀ r, s (V.t r) = τ (x (a.t r)) := fun r => by simpa using DFunLike.congr_fun s2 (.X r)
  have cardGt : s.comp (π.comp I.x) = τ.comp x := submoduleEqM el mvPolynomialIsHomogeneous ⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩ (valuationMembership a) c2 pm
    (fun r => sub_sub_sub_cancel_right _ _ (C (v (π (I.x r))) : PadicFrobenius.SubmoduleSystemMatrixCondition 1 T) ▸ sub_mem (s1 _) (x0 r))
    (mvPolynomialIdentity_129 fun r => (congrArg s (F.nb.1.1 r)).trans (s4Impl r))
  have synthInstanceCheckSynthOrder : constantCoeff.comp s = v := submoduleEqM el mvPolynomialIsHomogeneous V.pad V.etaleLam u.1.2 (Ideal.mem_span_singleton_self _) (fun r => by
      simpa using (Ideal.span_le (I := (idealValuationSubring p T).comap constantCoeff)).2 (by
        rintro _ (rfl | ⟨r, rfl⟩) <;> simp [Ideal.mem_span_singleton_self]) (s1 r))
    (MvPolynomial.ringHom_ext (fun c => by simpa using congrArg constantCoeff (DFunLike.congr_fun s3Impl c)) fun r => by
      simpa [s4Impl, t3Impl] using ((congrArg v (F.nb.1.1 r)).symm.trans
        ((DFunLike.congr_fun b1Impl _).trans (congrArg i (DFunLike.congr_fun e1 _).symm))).symm)
  obtain ⟨n', q⟩ := mulEqPow_9 (singleEqAdd e.tosubmoduleInProof_7) (unitsEqMul _ fun _ => isUnitInProof_18 (valuationSubringInProof_3 w e.toLoc).2.1.2) ln
  obtain ⟨f3Impl, f4, -⟩ := isHomogeneousIdentity M countableMvPolynomial a m a' m' N κ V _ _ _ F
  have ok := (((matrixInProof_23 _ a' m').2 _ lb).1)
  obtain ⟨r1, r2⟩ := distIdentity_6 _ _ _ ok T rfl (Fin 1) _ _ (e.subMemSubmodule a isLocalizationAway_4) (4 * N) (τ.comp x) (fun b => cond b (s.comp y) (τ.comp x'))
    (fun b => cond b ((g * n.map V.j * I.e.map π).map s) (Γ.map τ)) (((I.e.map π)⁻¹ * (n'.map V.j * g⁻¹)).map s) u.1 (by
      rw [cond_true, ← Matrix.map_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 (coeffGt I.fr.1.1) π)), mul_assoc,
        ← mul_assoc (n.map _), ← Matrix.map_mul, q, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
        smul_mul_assoc, one_mul, mul_smul_comm, mul_nonsing_inv _ (isUnitDet a1.1), Matrix.map_smul' _ _ _ (map_mul _),
        Matrix.map_one _ (map_zero _) (map_one _), map_pow, map_pow, map_natCast, map_natCast])
    (Bool.rec ⟨kerRange singleMembership τ, matrixMulVec _ _ _ ((matrixInProof_23 _ a m).2 _ la).1 T _ _ _ _ 1 ψ χ _ _ _ _ _ ok finrankEqSubmodule (ringHomCompAssoc f1 univPiFinset) (ringHomCompAssoc f2 univPiFinset) (matrixMapMul cm univPiFinset)⟩
      ⟨kerRange f4 s, fun d _ => cardGt ▸ valuationSubringToIsHausdorff w mvPolynomialSubring F.fl pa s isLocalizationAway_4 abcAndLogarithmicRadicalBound_7 d⟩)
    ((congrArg (RingHom.comp · y) synthInstanceCheckSynthOrder).trans (b2Impl.trans (RingHom.ext fun r => (t3Impl _).symm)))
    ((congrArg (fun f : _ →+* T => Matrix.map _ f) synthInstanceCheckSynthOrder).trans (b3Impl.trans (Matrix.ext fun r t => (t3Impl _).symm)))
  have := ((psImpl _ N a m a' m' κ _ _ _ _ _).2 f3Impl).1 _ s
  rw [s3Impl, cardGt, show s.comp y = _ from r1, show Matrix.map _ s = _ from r2, ← h₁.jjImpl, b1Impl, RingHom.comp_assoc J.j, ← e2,
    show C.comp (i.comp (i₀.comp j)) = τ.comp (PowerSeries.C.comp j) from RingHom.ext fun c => (t1 _).symm] at this
  exact ((psImpl _ N a m a' m' κ _ _ x x' Γ).1 _ τ).2.2
    (fun r d => by simpa using mapDvdIsSaturatedDvd ϑ.symm.toRingHom (isSaturatedMvPowerSeries ((ringHomInProof_2 o).inrBound u') _ d)) pa.1 this

end PureShimura.PadicEtaleCharts
