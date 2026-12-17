import P.SpecialClosureComplexity.AuxiliaryModularForms.EiTopologicalClosure

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.SpecialClosureComplexity PureShimura.E PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.Top.U Module PureShimura.AdelicGaloisAction IsUltrametricDist Filter Topology
open PureShimura.E.IsRegularIsAdicCompleteCondition hiding algebraMapIdentity_2 mapMatrixIdentity
open scoped PureShimura.E.IsRegularIsAdicCompleteCondition
open W (PrimeMatrixCondition aevalIff_2 IsStarProjectionCondition)
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
variable {n N : ℕ} {D₀ D : Dt} {ι α : submoduleInProof_31 D₀ D} {β : FlipCondition n ℚ}
theorem mvPolynomialIdentity_670 {K : Type} [Field K] [CharZero K] {a b : Type} (c : ℚ) (A : Matrix a b ℚ) : mvPolynomialInProof_5 K (c • A) = (c : K) • mvPolynomialInProof_5 K A :=
  Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem isUnitNonsingInvDetIsUnit_2 (h : MvPolynomialIsHomogeneousCondition_2 N β) : MvPolynomialIsHomogeneousCondition_2 N β⁻¹ :=
  let ⟨a, b, A, B, c, d⟩ := h
  ⟨a, (isUnit_nonsing_inv_det β b.isUnit).ne_zero, B, A, d, by rwa [nonsing_inv_nonsing_inv β b.isUnit]⟩
theorem mapOneCastNatCast {M : ℕ} (h : MvPolynomialIsHomogeneousCondition_2 N β) (d : N ∣ M) (p : 0 < M) : MvPolynomialIsHomogeneousCondition_2 M β := by
  obtain ⟨k, rfl⟩ := d
  have e : SubgroupZModCondition.isAlgebraicIff ((k : ℤ) • 1) = (k : ℚ) • (1 : FlipCondition n ℚ) := (torsionPointsEq _ _).trans (by rw [map_one, Int.cast_natCast])
  exact mul_one β ▸ derivationInProof_15 h ⟨Nat.pos_of_mul_pos_left p, by simp, _, _, e, by rwa [inv_one]⟩
theorem denMemSubmodule (x : submoduleZModEqCol ι) {Y : ℕ} (b : PrimeMatrixCondition D₀ D ι 1 Y)
    (s : ∀ a, zeroLocusGt a ∈ Submodule.span ℤ {v | ∃ z x, E.TrdegOverCondition_2 D ⊤ z ∧ v = SubgroupZModCondition.isAlgebraicIff z *ᵥ ι *ᵥ zeroLocusGt x}) {β : FlipCondition D.n ℚ} (a : D.Hom D β)
    (l : β ∈ isHomogeneousMemAlgebraMap D.L ℚ) (d : MvPolynomialIsHomogeneousCondition_2 N β) : PrimeMatrixCondition D₀ D (β * ι) N Y ∧ (∀ i j, ((β * ι) i j).den ∣ N) ∧
      (∀ ω ∈ W.TrdegOverCondition_2 D₀, ∃ ω' ∈ W.TrdegOverCondition_2 D, β * ι * ω = ω' * (β * ι) ∧ ι * ω = ω' * ι) ∧
      ∀ a, (N : ℚ) • zeroLocusGt a ∈ Submodule.span ℤ {v | ∃ z x, E.TrdegOverCondition_2 D ⊤ z ∧ v = SubgroupZModCondition.isAlgebraicIff z *ᵥ (β * ι) *ᵥ zeroLocusGt x} := by
  obtain ⟨p, z, A, B, e, e'⟩ := d
  have i := mul_nonsing_inv β z.isUnit
  have c : ∀ X ∈ prodGt D.L ℚ, ∀ v, β *ᵥ X *ᵥ ι *ᵥ v = X *ᵥ (β * ι) *ᵥ v := fun X q v => by
    rw [mulVec_mulVec _ β, coefficientNormIffAddSubgroup.1 l X q, ← mulVec_mulVec, mulVec_mulVec v]
  have totalDegreeIffEval : ∀ i j, ((β * ι) i j).den ∣ N := fun i j => by
    have : AdelicGaloisAction.isAlgebraicIff (A * x.J) = (N : ℚ) • (β * ι) := (Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ (· * ·) e x.j).trans (Matrix.smul_mul _ _ _))
    rw [eq_div_of_mul_eq (Nat.cast_ne_zero.2 p.ne') ((mul_comm _ _).trans (congrFun₂ this i j).symm), ← Int.natCast_dvd_natCast]
    exact (show Rat.divInt ((A * x.J) i j) N = _ from Rat.divInt_eq_div _ _) ▸ Rat.den_dvd _ _
  refine ⟨⟨⟨N, p, le_rfl, totalDegreeIffEval⟩, (rank_mul_eq_right_of_isUnit_det _ _ z.isUnit).trans b.2.1, x.varLocalHeight.mul a.1, fun y u =>
    aevalIffIdentity β ι y ▸ a.2 _ (b.2.2.2.1 y u), b.2.2.2.2.1, fun v _ => ?_⟩, totalDegreeIffEval, fun ω w => (x.cenImpl w).imp fun ω' q => ⟨q.1, by
      rw [Matrix.mul_assoc, q.2, ← Matrix.mul_assoc, mulIff_10.1 l _ q.1, Matrix.mul_assoc], q.2⟩, fun v => ?_⟩
  · rw [← one_mulVec v, ← i, ← mulVec_mulVec, ← mulVecLin_apply, ← Submodule.mem_comap]
    refine x.top (fun X q v => ?_) _
    exact Submodule.subset_span ⟨X, v, mvPolynomialIff_2.1 q, c X q v⟩
  · rw [show (N : ℚ) • zeroLocusGt v = β.mulVecLin.restrictScalars ℤ (zeroLocusGt (B *ᵥ v)) from show _ = β *ᵥ _ by
      rw [castInProof, show AdelicGaloisAction.isAlgebraicIff B = _ from e', mulVec_mulVec, mul_smul_comm, i, smul_mulVec, one_mulVec], ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ (s _)
    rintro _ ⟨z, v, q, rfl⟩
    exact Submodule.subset_span ⟨z, v, q, c _ (subgroupZModMemProdGt q) _⟩
theorem ackBound {l : ℕ} (h : 1 < l) (K Q c : ℕ) : ∃ m, 0 < m ∧ K * (Q * m) ^ c < l ^ m := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt c (Nat.one_lt_cast (α := ℝ).2 h)).const_mul (K * Q ^ c : ℝ)
  obtain ⟨m, a, b⟩ := ((eventually_gt_atTop 0).and (this.eventually_lt_const (u := 1) (by simp))).exists
  rw [← mul_div_assoc, div_lt_one (by positivity), mul_assoc, ← mul_pow] at b
  exact ⟨m, a, by exact_mod_cast b⟩
variable {l : ℕ} [Fact l.Prime] {C₀ : D₀.BaseBaseIsAlgebraicYData} {C : D.BaseBaseIsAlgebraicYData} {k : snocLast} {m : ℕ} {𝔥 : adjoinFiniteDimensional D.n ℚ_[l]} {ε : FlipCondition D.n ℚ_[l]}
theorem intInProof_2 {d j c : ℕ} (h : MvPolynomialIsHomogeneousCondition_2 (d * l ^ j) β) (a : ‖idealEqFinrank ℚ_[l] β‖ ≤ l ^ c) (b : ‖idealEqFinrank ℚ_[l] β⁻¹‖ ≤ l ^ c) : MvPolynomialIsHomogeneousCondition_2 (d * l ^ c) β := by
  have q : ∀ (β : FlipCondition n ℚ) A, SubgroupZModCondition.isAlgebraicIff A = ((d * l ^ j : ℕ) : ℚ) • β → ‖idealEqFinrank ℚ_[l] β‖ ≤ l ^ c → ∃ A, SubgroupZModCondition.isAlgebraicIff A = ((d * l ^ c : ℕ) : ℚ) • β :=
    fun β A e a => ExistsSubsetImageFiniteAndNonsingTheory.int (l := l) (valueNeZero_109 ExistsSubsetImageFiniteAndNonsingTheory.mvPolynomialPolynomial (j := j) (A := (l ^ c : ℤ) • A) ((torsionPointsEq _ _).trans (by
      rw [show adjoinEqA ℚ A = _ from e, smul_smul, smul_smul]; congr 1; push_cast; ring))) (by
        rw [matrixSubIdentityEq, norm_smul, Rat.cast_natCast, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, mul_assoc]
        exact mul_le_one₀ (norm_natCast_le_one _ d) (by positivity) (inv_mul_le_one_of_le₀ a (by positivity)))
  obtain ⟨p, z, A, B, e, e'⟩ := h
  obtain ⟨A', f⟩ := q _ A e a
  obtain ⟨B', f'⟩ := q _ B e' b
  exact ⟨Nat.mul_pos (Nat.pos_of_mul_pos_right p) (mvPolynomialPolynomial c), z, A', B', f, f'⟩
theorem aevalIffIdentity_10 (primeInProof : YUCondition) (a : D₀.Hom D α) {σ y u u'} {g : FlipCondition D₀.n ℚ_[l]} {g' : FlipCondition D.n ℚ_[l]} (p : C₀.SrcTgtCoreConditionToRData σ y y u) (q : C.SrcTgtCoreConditionToRData σ (aevalIff_2 α y) (aevalIff_2 α y) u')
    (t : subfieldInProof_3 u g) (t' : subfieldInProof_3 u' g') : ∃ β : submoduleInProof_31 D₀ D, D₀.Hom D β ∧ aevalIff_2 α y = aevalIff_2 β y ∧ g' * mvPolynomialInProof_5 ℚ_[l] α = mvPolynomialInProof_5 ℚ_[l] β * g := by
  obtain ⟨β, b, ⟨d, A, B, d0, e, e', c⟩, r⟩ := primeInProof D₀ D C₀ C σ α y y _ u u' a p q
  have := (ExpCondition_3.mul t' (.const A)).eq ((ExpCondition_3.const B).mul t) fun j => c _ (mvPolynomialPolynomial j)
  rw [← mvPolynomialCast, ← mvPolynomialCast, e, e', mvPolynomialIdentity_670, mvPolynomialIdentity_670, Matrix.smul_mul, Matrix.mul_smul] at this
  exact ⟨β, b, r, smul_right_injective _ (by simpa using d0.ne') this⟩
theorem existsExistsSubfieldPrime (primeInProof : YUCondition) (tendstoGtAtTop_2 : ExpSymSubgroupCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) (x : submoduleZModEqCol ι) (a : D₀.Hom D ι) {y} (isHomogeneousIdentity : Top.SubfieldWittVectorCondition D₀ (D₀.subDep y)) (h : C₀.subalgebraInProof k y) {g' : FlipCondition D.n ℚ_[l]}
    (m : g' ∈ subfieldOneMem l C k (aevalIff_2 ι y)) : ∃ g ∈ subfieldOneMem l C₀ k y, x.ex _ g = g' := by
  obtain ⟨u', ⟨σ, f, q⟩, t'⟩ := id m
  obtain ⟨u, p⟩ := (univPiFinset D₀ C₀ k y h).2.1 σ f
  obtain ⟨g, t⟩ := existsSubfield (l := l) p
  have m' : g ∈ subfieldOneMem l C₀ k y := ⟨u, ⟨σ, f, p⟩, t⟩
  obtain ⟨β, b, r, e⟩ := aevalIffIdentity_10 primeInProof a p q t t'
  obtain rfl := evalIdentity_11 isHomogeneousIdentity (appIdentity_13 a.1 b.1 r) fun ω w => (x.cenImpl w).imp fun ω' s => ⟨s.2, Matrix.map_injective Rat.cast_injective
    (show mvPolynomialInProof_5 ℚ_[l] _ = mvPolynomialInProof_5 ℚ_[l] _ by
      have : mvPolynomialInProof_5 ℚ_[l] (β * ω) * g = mvPolynomialInProof_5 ℚ_[l] (ω' * β) * g :=
        calc mvPolynomialInProof_5 ℚ_[l] (β * ω) * g = mvPolynomialInProof_5 ℚ_[l] β * (g * mvPolynomialInProof_5 ℚ_[l] ω) := by
              rw [mvPolynomialIdentity_15, Matrix.mul_assoc, show g * mvPolynomialInProof_5 _ ω = mvPolynomialInProof_5 _ ω * g from fderivExpCondition tendstoGtAtTop_2 m' ω w]
          _ = g' * mvPolynomialInProof_5 ℚ_[l] (ι * ω) := by rw [← Matrix.mul_assoc, ← e, Matrix.mul_assoc, mvPolynomialIdentity_15]
          _ = _ := by rw [s.2, mvPolynomialIdentity_15, ← Matrix.mul_assoc, show g' * mvPolynomialInProof_5 _ ω' = mvPolynomialInProof_5 _ ω' * g' from fderivExpCondition tendstoGtAtTop_2 m ω' s.1, Matrix.mul_assoc, e,
              ← Matrix.mul_assoc, ← mvPolynomialIdentity_15]
      simpa only [Matrix.mul_assoc, (mulEqLie (adjugateMatrix_3 m').1).1, Matrix.mul_one] using congrArg (fun A : PrimrecConstCondition D.n D₀.n ℚ_[l] => A * g⁻¹) this)⟩
  exact ⟨g, m', x.expIdentity_7 (evalIff_10.1 (fderivExpCondition tendstoGtAtTop_2 m')) (evalIff_10.1 (fderivExpCondition tendstoGtAtTop_2 m)) e⟩
theorem idealEqLog (m0 : modelInProof_2) {y} (h : ∀ g ∈ subfieldOneMem l C k y, ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) (p : 0 < N) (d : 3 ∣ N) (d' : l ^ m ∣ N) (u) (q : DualCondition C k y u) :
    ∀ γ ∈ singleIdentityLeD m 𝔥, ∃ γ' ∈ singleIdentityLeD m 𝔥, expSym N (u N * γ.1) (γ'.1 * u N) := fun γ w => by
  obtain ⟨σ, f, r⟩ := id q
  obtain ⟨g, t⟩ := existsSubfield (l := l) r
  obtain ⟨x', v, r', c⟩ := (linExpSym C).tot N σ y y u p d r _ (arithmeticActionMembership w.1 (C.wf _ _ _ _ r).1)
  obtain ⟨β, b, -, c'⟩ := (m0 D (linExpSym C) σ y y u r).2.1 γ w.1 x' v r'
  have e := expSym_2 (expSym_5 (isSymmInProof c) expSym_3) (c' N p)
  obtain ⟨g, k, rfl⟩ := gIdentity_16 (adjugateMatrix_3 ⟨u, q, t⟩)
  have gp : g ∈ StabilizerModPrimePow m D.L 𝔥 := ⟨k, matrixInProof_472 (h _ ⟨u, q, t⟩)⟩
  have s := (normLeHouse (by positivity)).2 (normBoundInProof_40 r t p d' expSym_3)
  have o : (memPts_2 l β * g)⁻¹ * (g * memPts_2 l γ) ∈ StabilizerModPrimePow m D.L 𝔥 := mulMemSubmoduleSystem (mul_mem (memPtsMemIntermediateField b) k) (mul_mem k (memPtsMemIntermediateField w.1)) (by
    rw [Units.val_mul, Units.val_mul, memPtsIdentity, memPtsIdentity]
    refine triImpl (triImpl ?_ ((normLeHouse (by positivity)).2 (expSymIffNorm.1 (expSym_4 d' e)))) ?_
    · rw [mulIdentity_413, ← sub_mul]; exact (finrankEqProd (nz γ.1) _).trans s
    · rw [mulIdentity_413, ← mul_sub]; exact (nlImpl (nz β.1) _).trans ((norm_sub_rev _ _).trans_le s))
  have := mul_mem (mul_mem (mul_mem gp (show memPts_2 l γ ∈ _ from w.2)) (inv_mem o)) (inv_mem gp)
  rw [show g * memPts_2 l γ * ((memPts_2 l β * g)⁻¹ * (g * memPts_2 l γ))⁻¹ * g⁻¹ = memPts_2 l β by group] at this
  exact ⟨β, ⟨b, this⟩, e⟩
theorem mulMembership_43 {γ : memPts D.n} (w : γ ∈ D.subMembership 3) {x} (h : x ∈ D.X) {g} (m : g ∈ subfieldOneMem l C k (arithmeticAction γ x)) :
    isHomogeneousDvdCastRingHom l γ⁻¹.1 * (g * isHomogeneousDvdCastRingHom l γ.1) ∈ subfieldOneMem l C k x :=
  let ⟨_, ⟨_, f, r⟩, t⟩ := m
  ⟨_, ⟨_, f, C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ ((C.one x h _ fun _ => γ.1).2 ⟨γ, w, rfl, fun _ _ => expSym_3⟩) r)
    ((C.one _ (arithmeticActionMembership w h) x fun _ => γ⁻¹.1).2 ⟨γ⁻¹, inv_mem w, by rw [← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval], fun _ _ => expSym_3⟩)⟩,
    (ExpCondition_3.const _).mul (ExpCondition_3.mul t (.const _))⟩
variable (l) in
theorem mulIdentity_765 (ul : PrimeCoprimeCondition) (x : submoduleZModEqCol ι) (a : D₀.Hom D ι) {γ : memPts D₀.n} (w : γ ∈ D₀.subMembership 3) : ∃ γ' : memPts D.n, AdicIndexBounds.existsIsUnitFactorial γ' ∈ AdicIndexBounds.Q D ∧
    (AdicIndexBounds.existsIsUnitFactorial γ').1 * ι = ι * SubgroupZModCondition.isAlgebraicIff γ.1 ∧ (memPts_2 l γ').1 = x.ex _ (isHomogeneousDvdCastRingHom l γ.1) := by
  have q := primeTwoLeRflMem ul w
  have i := x.expEqOne_4 q (idealIdentityIdentity γ).1
  have e := fun A => x.expIdentity_6 (Int.castRingHom ℚ) A
  have i' : x.ex ℤ γ.1 * x.ex ℤ γ⁻¹.1 = 1 := Matrix.map_injective (Int.castRingHom ℚ).injective_int
    (show Matrix.map _ _ = Matrix.map _ _ by rw [Matrix.map_mul, e, e, Matrix.map_one _ (map_zero _) (map_one _)]; exact i)
  have y0Impl : D₀.y₀ ∈ D₀.X := mem_connectedComponentIn D₀.mem
  have r : x.ex ℚ (SubgroupZModCondition.isAlgebraicIff γ.1) * ι = ι * SubgroupZModCondition.isAlgebraicIff γ.1 := x.mvPolynomialIdentity_84 q
  have e' : (AdicIndexBounds.existsIsUnitFactorial ⟨_, _, i', mul_eq_one_comm.1 i'⟩).1 = x.ex ℚ (SubgroupZModCondition.isAlgebraicIff γ.1) := e _
  refine ⟨_, qParamIff (e' ▸ existsIsFractionRingAeval (x.mulEqOne_44 q (subfieldMembership two_pos w).1.1) i (a.2 _ y0Impl) ?_) (e' ▸ x.injMatrixMem q), e' ▸ r,
    (memPtsIdentity _).trans (x.expIdentity_6 (Int.castRingHom ℚ_[l]) γ.1)⟩
  rw [show ι.map _ *ᵥ _ = aevalIff_2 ι D₀.y₀ from rfl, ← aevalIffIdentity, r, aevalIffIdentity, aevalIffEqArithmeticAction_4]
  exact a.2 _ (arithmeticActionMembership w y0Impl)
theorem submoduleSystemMembership_8 {c : ε ∈ prodGt D.L ℚ_[l]} {i : ε * ε = ε} (z : 0 < m) {u : subgroupInProof_24 l D.L} (d : ‖ε * (u.1.1 - 1)‖ ≤ ‖(l : ℚ_[l])‖ ^ m) :
    IsAlgebraicSubringCondition_2 c i u ∈ StabilizerModPrimePow m D.L 𝔥 := by
  rw [show ε * (u.1.1 - 1) = (IsAlgebraicSubringCondition_2 c i u).1 - 1 from show _ = epImpl ε _ - 1 by rw [epImpl]; noncomm_ring] at d
  obtain ⟨g', j, a, b⟩ := unfoldInl (d.trans_lt (pow_lt_one₀ tendstoGtAtTop.le residueIffSub z.ne'))
  exact ⟨⟨mulAssocAddMulVec c i u.2.1, a, Units.inv_eq_of_mul_eq_one_right j ▸ b⟩, matrixInProof_619 (StabilizerModPrimePow m D.L 𝔥).one_mem.2 d⟩
set_option maxHeartbeats 800000 in
theorem sumCongrDotProductSmulEq (c : ε ∈ prodGt D.L ℚ_[l]) (i : ε * ε = ε) (e1 : ‖ε‖ ≤ 1) (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) {b t : AdicIndexBounds.subalgebraInProof_2 D.n} {γ : memPts D.n}
    {ν g W v : IsHomogeneousAevalCondition D.n l} {κ G : FlipCondition D.n ℚ_[l]} {j d s : ℕ} (rNeEval : b ∈ AdicIndexBounds.Q D) (cardLeIntermediateField : t ∈ AdicIndexBounds.Q D) (hQDistinct : AdicIndexBounds.existsIsUnitFactorial γ ∈ AdicIndexBounds.Q D) (t1 : t ≠ 1)
    (dbImpl : MvPolynomialIsHomogeneousCondition_2 (l ^ j) b.1) (nb : ‖idealEqFinrank ℚ_[l] b.1‖ ≤ l ^ j ∧ ‖idealEqFinrank ℚ_[l] b.1⁻¹‖ ≤ l ^ j) (dt : MvPolynomialIsHomogeneousCondition_2 d t.1) (z : 0 < m) (measurableGtMvPolynomial : m ≤ j)
    (k1Impl : ‖κ - 1‖ < ‖(l : ℚ_[l])‖ ^ m) (k2Impl : idealEqFinrank _ b.1 = κ * G) (k3 : idealEqFinrank _ b.1 * ε = κ * ε) (e : memPts_2 l γ = ν * g * W * v)
    (hν : ν ∈ subgroupInProof_24 l D.L) (n : ‖ν.1 - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (3 * j)) (hg : g ∈ subgroupInProof_24 l D.L) (subringInProof_22 : g ∈ StabilizerModPrimePow m D.L 𝔥) (comapIffValuation : Commute v (AdicIndexBounds.existsCastSubmatrix l t))
    (valuationLePow : ∀ T ∈ ({W * AdicIndexBounds.existsCastSubmatrix l t * W⁻¹, (W * AdicIndexBounds.existsCastSubmatrix l t * W⁻¹)⁻¹} : Set _), ‖G * g.1 * T.1 * (G * g.1)⁻¹‖ ≤ l ^ s) :
    b * AdicIndexBounds.existsIsUnitFactorial γ * t * (b * AdicIndexBounds.existsIsUnitFactorial γ)⁻¹ ∈ DDImpl m 𝔥 (W * AdicIndexBounds.existsCastSubmatrix l t * W⁻¹).1 c i (d * l ^ s) := by
  obtain ⟨κ', i1Impl, -⟩ := unfoldInl (k1Impl.trans_le normLeOneInProof_10)
  obtain ⟨κ, rfl⟩ := IsUnit.of_mul_eq_one _ i1Impl
  obtain rfl : G = (κ⁻¹ * AdicIndexBounds.existsCastSubmatrix l b).1 := ((Units.inv_mul_eq_iff_eq_mul κ).2 k2Impl).symm
  have q : AdicIndexBounds.existsCastSubmatrix l (b * AdicIndexBounds.existsIsUnitFactorial γ * t * (b * AdicIndexBounds.existsIsUnitFactorial γ)⁻¹) = AdicIndexBounds.existsCastSubmatrix l b * ν * g * (W * AdicIndexBounds.existsCastSubmatrix l t * W⁻¹) * (AdicIndexBounds.existsCastSubmatrix l b * ν * g)⁻¹ := by
    rw [map_mul, map_mul, map_inv, map_mul, show AdicIndexBounds.existsCastSubmatrix l (AdicIndexBounds.existsIsUnitFactorial γ) = _ from e, mul_assoc _ _ (AdicIndexBounds.existsCastSubmatrix l t), mul_assoc _ v, comapIffValuation.eq]
    group
  have n1 : ‖(AdicIndexBounds.existsCastSubmatrix l b * ν * (AdicIndexBounds.existsCastSubmatrix l b)⁻¹).1 - 1‖ < 1 := by
    rw [show (AdicIndexBounds.existsCastSubmatrix l b * ν * (AdicIndexBounds.existsCastSubmatrix l b)⁻¹).1 - 1 = idealEqFinrank _ b.1 * (ν.1 - 1) * idealEqFinrank _ b.1⁻¹ by
      rw [mul_sub, sub_mul, mul_one, ← map_mul, ← coe_units_inv, b.mul_inv, map_one]; rfl]
    refine ((norm_mul₃_le).trans (mul_le_mul (mul_le_mul nb.1 n (norm_nonneg _) (by positivity)) nb.2 (norm_nonneg _)
      (by positivity))).trans_lt (lt_of_eq_of_lt ?_ (pow_lt_one₀ (tendstoGtAtTop (l := l)).le residueIffSub (z.trans_le measurableGtMvPolynomial).ne'))
    have := (ExistsSubsetImageFiniteAndNonsingTheory.expLeY (l := l)).trans' one_pos
    rw [Padic.norm_p, inv_pow, inv_pow, pow_mul']
    field_simp
  obtain ⟨κ₁, i2Impl, a1, a2⟩ := unfoldInl (normStrictBound_3 le_rfl n1 (k1Impl.trans_le normLeOneInProof_10))
  rw [← Units.val_mul] at i2Impl a1
  rw [← Units.inv_eq_of_mul_eq_one_right i2Impl] at a2
  have sumGtNorm : ∀ T ∈ ({W * AdicIndexBounds.existsCastSubmatrix l t * W⁻¹, (W * AdicIndexBounds.existsCastSubmatrix l t * W⁻¹)⁻¹} : Set _),
      ‖(AdicIndexBounds.existsCastSubmatrix l b * ν * g * T * (AdicIndexBounds.existsCastSubmatrix l b * ν * g)⁻¹).1‖ ≤ l ^ s := fun T u => by
    have := valuationLePow T u
    rw [← Units.val_mul, ← coe_units_inv, ← Units.val_mul, ← Units.val_mul] at this
    rw [show AdicIndexBounds.existsCastSubmatrix l b * ν * g * T * (AdicIndexBounds.existsCastSubmatrix l b * ν * g)⁻¹ = AdicIndexBounds.existsCastSubmatrix l b * ν * (AdicIndexBounds.existsCastSubmatrix l b)⁻¹ * κ * (κ⁻¹ * AdicIndexBounds.existsCastSubmatrix l b * g * T *
      (κ⁻¹ * AdicIndexBounds.existsCastSubmatrix l b * g)⁻¹) * (AdicIndexBounds.existsCastSubmatrix l b * ν * (AdicIndexBounds.existsCastSubmatrix l b)⁻¹ * κ)⁻¹ by group]
    exact (finrankEqProd a2 _).trans ((nlImpl a1 _).trans this)
  have d1 := derivationInProof_15 dbImpl (onePosIsUnitIffIsUnitDet γ)
  refine ⟨mul_mem (mul_mem (mul_mem rNeEval hQDistinct) cardLeIntermediateField) (inv_mem (mul_mem rNeEval hQDistinct)), fun z => t1 (conj_eq_one_iff.1 z),
    intInProof_2 (j := j + j) ?_ ((congrArg (‖·.1‖) q).trans_le (sumGtNorm _ (.inl rfl))) ?_, ⟨_, subgroupMembership_3 rNeEval⟩ * ⟨ν, hν⟩ * ⟨g, hg⟩,
    congrArg Units.val ((congrArg (· * _) q).trans (inv_mul_cancel_right _ _)), ?_⟩
  · have := derivationInProof_15 (derivationInProof_15 d1 dt) (isUnitNonsingInvDetIsUnit_2 d1)
    rwa [mul_one, mul_comm _ d, mul_assoc d, ← pow_add, ← Units.val_mul, ← coe_units_inv] at this
  · have := sumGtNorm _ (.inr rfl)
    rw [← conj_inv, ← q, ← map_inv] at this
    rwa [← coe_units_inv]
  · rw [map_mul, map_mul]
    refine mul_mem (mul_mem (submoduleSystemMembership_8 z ?_) (submoduleSystemMembership_8 z ((nlImpl e1 _).trans (n.trans (pow_le_pow_of_le_one tendstoGtAtTop.le residueIffSub.le (by omega))))))
      ⟨intermediateFieldMembership_7 e1 (normLeOneInProof_6 e1 subringInProof_22.1.2.1) (normLeOneInProof_6 e1 subringInProof_22.1.2.2), (matrixIff_32 h).2 subringInProof_22.2⟩
    rw [mul_sub, ← coefficientNormIffAddSubgroup.1 (subgroupMembership_3 rNeEval).2 ε c, show (AdicIndexBounds.existsCastSubmatrix l b).1 * ε = _ from k3, mul_one, ← sub_one_mul]
    exact (finrankEqProd e1 _).trans k1Impl.le
end PureShimura.E7
