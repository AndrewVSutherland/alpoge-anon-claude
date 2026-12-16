import P.PadicFrobeniusMethod.WeightSupportedMatrices.XIsRegular
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MatrixIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.Y
open Matrix K A MvPowerSeries
open FrobeniusMatrices (aevalIdentity_7 isAlgebraicValuation analyticAtGtDet addMemIsUnitNonsingInvIff isUnitOneDiagonal kerRange evalIff_3 derivationSubmoduleIdentity)
open submoduleInProof_18 (submoduleSubmonoidEnd idealSpan_5 nilCons idealBound_4 factorialMemIdeal phiReplace existsMatrixLift)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p M N L L' : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {y y' z z' : MatrixMvPolynomialCondition D.n ℝ} {α β : FlipCondition D.n ℚ}
  {u u' v v' κ : FlipCondition D.n (expAevalIdentity p)} {τ' : e.w.V →+* e.w.V} {a a' b b' : EtaleCoordinates e.w 𝒞 e.s L} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  {A : Type} [CommRing A]
theorem subringSubtype_3 (h3 : 3 < p) (l : 3 ∣ L) {c : EtaleCoordinates e.w 𝒞 e.s L'} {η g x E} (o : matrixInProof_3.Over a c η g 1) (h : a.subringInProof_3 x y E) :
    c.subringInProof_3 (x.comp η) y ((g.1.map x).map e.w.V.subtype * E) := by
  obtain ⟨E₁, E', h1, h2, q⟩ := o.2.2.2 x y E h
  rw [Nat.cast_one, one_smul, singleIdentity_4, Matrix.mul_one, ← eIdentity_3 h3 l h h1] at q
  rwa [adjoinIff, q] at h2
theorem traceEqSum : e.w.ValuationValuationSubringCondition e.v.σ := fun x m => e.toLoc.valuationStrictBound_2.2 ((e.v.fr x).2 ((e.valuationLePow_2 x).1 m))
variable (τ' ι u) in
structure subgroupInProof : Prop where
  m : a ∈ e.𝒜 L ∧ b ∈ e.𝒜 L
  u0 : ∃ y y', ExistsSingleSubfieldCondition 𝒞 y y' u e.v.σ
  t : ∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c
  Φ : ∀ φ φ', matrixInProof_3.Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (e.Φ b φ').map ι = e.Φ a φ
  on : ∀ x y E y' v, a.subringInProof_3 x y E → ExistsSingleSubfieldCondition 𝒞 y y' v e.v.σ → SubfieldCoprimeCondition L v u → ∃ E', b.subringInProof_3 ((τ'.comp x).comp ι.toRingHom) y' E' ∧
    ∃ c ∈ e.𝒜 3, ∃ z, c.subringInProof_3 z y E ∧ c.subringInProof_3 (τ'.comp z) y' E'
theorem matrixSuccEq (g : FlipCondition e.s.N e.K) : (e.C g).map e.v.σ = e.C (g.map e.σ) := Matrix.ext fun _ _ => (e.hK.1 _).symm
theorem succLocEq (b h : FlipCondition e.s.N e.K) : (e.matrixMvPolynomial_3 b N h).map e.σ = e.matrixMvPolynomial_3 (b.map e.σ) N (h.map e.σ) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Loc.matrixMvPolynomial_3, Loc.matrixMvPolynomial_3, Matrix.map_mul, ih]
theorem subalgebraMembership_2 {Λ S} (s : S = ⊤ ∨ S = e.W.toSubring) {g : FlipCondition e.s.N e.K} (h : g ∈ ChevalleyGroups.G e.H Λ S) : g.map e.σ ∈ ChevalleyGroups.G e.H Λ S :=
  kerRange_2 two_ne_zero.isUnit e.σ.toRingHom (by
    rcases s with rfl | rfl
    exacts [fun _ _ => trivial, fun a h => (e.toRingHomSubtype ⟨a, h⟩).2]) le_rfl h
theorem inlComapIdentity {Λ b h G} (w : e.Wf Λ b h G) : e.Wf Λ (b.map e.σ) (h.map e.σ) (G.map e.toRingHomSubtype) := ⟨subalgebraMembership_2 (.inl rfl) w.1, comapIdentity_4 w.2.1 _, by
  have := congrArg (·.map e.σ.toRingHom) w.2.2
  simp only [Matrix.map_mul, matrixMapMulEq, map_natCast] at this
  exact this⟩
theorem mvPolynomialEqToRingHom {j : e.W →+* A} {s : A →+* A} {σ : e.W →+* e.W} (c : (s.comp j).comp σ = j) (x x' Γ) (f : PadicFrobenius.ValuationSubmonoidCondition e b b') :
    s (val e a a' j x x' Γ (MvPolynomial.rename (Sum.map ι (Sum.map ι' id)) (MvPolynomial.map σ f))) =
      val e b b' j ((s.comp x).comp ι.toRingHom) ((s.comp x').comp ι'.toRingHom) (Γ.map s) f := by
  rw [val, val, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_map, c]
  exact congrArg (MvPolynomial.eval₂ j · f) (funext (by rintro (_ | _ | _) <;> rfl))
theorem toLocMvPowerSeries (psImpl : PrimeLiftCondition) (bij : Function.Bijective e.toRingHomSubtype) {r : subringPadicAlgCl e.toLoc} {Λ b h h' G G' Γ} (o : SubtypePairCondition e.toLoc r Λ N b h h' G G' Γ) :
    SubtypePairCondition e.toLoc r Λ N (b.map e.σ) (h.map e.σ) (h'.map e.σ) (G.map (MvPowerSeries.map e.toRingHomSubtype)) (G'.map (MvPowerSeries.map e.toRingHomSubtype))
      (Γ.map (MvPowerSeries.map e.toRingHomSubtype)) := by
  obtain ⟨G₀, G₀', γ, w, w', q, pr, ⟨g₀, α, α', β, β', a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7⟩, n, n'⟩ := o
  have c := integralBound psImpl mvPolynomialIsHomogeneous r.finrankEqSubmodule.1
  generalize hs : MvPowerSeries.map e.toRingHomSubtype = s at c ⊢
  have maxInProof_6 : ∀ g : FlipCondition e.s.N e.W, (g.map e.toRingHomSubtype).map C = (g.map C).map s := fun g => by
    rw [← hs]; exact Matrix.ext fun i j => (map_C e.toRingHomSubtype (g i j)).symm
  have hh : ∀ {G : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)}, (p : SubmoduleSystemMatrixCondition 1 e.W) ∣ coeffEqSum e.H e.μ (G.map s) → (p : SubmoduleSystemMatrixCondition 1 e.W) ∣ coeffEqSum e.H e.μ G := fun {G} d => by
    have := map_dvd (MvPowerSeries.map (RingEquiv.ofBijective _ bij).symm.toRingHom) (dvd_trans d (dvd_of_eq
      (show coeffEqSum e.H e.μ (G.map s) = s (coeffEqSum e.H e.μ G) from (s.map_det _).symm)))
    rwa [map_natCast, ← hs, show ∀ f, MvPowerSeries.map (RingEquiv.ofBijective _ bij).symm.toRingHom (MvPowerSeries.map e.toRingHomSubtype f) = f
      from fun f => MvPowerSeries.ext fun i => (RingEquiv.ofBijective _ bij).symm_apply_apply _] at this
  have k : ∀ k ∈ ({α, α', β, β'} : Set _), DerivationSubmoduleDiagonalCondition e.H Λ (k.map s) ∧ (k.map s).map constantCoeff = 1 := fun k m =>
    ⟨aevalIdentity_7 (a2 k m).1 s, by rw [← matrixEqOne_4 e.toRingHomSubtype, ← (a2 k m).2, ← hs]; rfl⟩
  refine ⟨_, _, γ.map e.toRingHomSubtype, inlComapIdentity w, inlComapIdentity w', ?_, ⟨⟨comapIdentity_4 pr.wn.1 _, comapIdentity_4 pr.wn.2 _⟩, mvPolynomialInProof_73 pr.up _, mvPolynomialInProof_41 pr.mvPolynomialNeAeval _ rfl⟩,
    ⟨g₀.map e.toRingHomSubtype, α.map s, α'.map s, β.map s, β'.map s, by rw [a1, Matrix.map_mul, derivationSubmoduleIdentity], ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun d => n (hh d), fun d => n' (hh d)⟩
  · have := congrArg (·.map e.σ.toRingHom) q
    simp only [Matrix.map_mul, matrixMapMulEq, map_natCast, map_pow] at this
    exact this
  · rintro _ (rfl | rfl | rfl | rfl) <;> exact k _ (by simp)
  · rw [maxInProof_6, ← Matrix.map_mul, a3, Matrix.map_mul]
  · rw [maxInProof_6, ← derivationSubmoduleIdentity s, ← Matrix.map_mul, ← Matrix.map_mul, a4Impl, Matrix.map_mul (L := _ * _)]
  · rw [ackBound_2, maxInProof_6, ofRealIdentity_4 s c, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, derivationSubmoduleIdentity, evalIff_3 (analyticAtGtDet (aevalIdentity_7 (a2 β (by simp)).1 _))]
  · rw [maxInProof_6, ← Matrix.map_mul, ackBound_3, Matrix.map_mul]
  · rw [maxInProof_6, a7, Matrix.map_mul]
section
variable (K : submoduleSubmonoidEnd p e.H e.μ ⊤) (T : subgroupInProof u τ' ι)
include T
theorem subgroupInProof.filterInProof_4 (φ φ' i) : MvPowerSeriesLiftCondition e.H (e.subMemSubmodule a φ) (e.subMemSubmodule b φ') (a.d i) (.id _) ι.toRingHom (1 : FlipCondition _ _)⁻¹ := by
  rw [MvPowerSeriesLiftCondition, inv_one, Matrix.one_mul, Matrix.mul_one, show (1 : FlipCondition _ a.R).map (a.d i) = 0 from Matrix.ext fun k l => by
    rw [map_apply, one_apply]; split_ifs <;> simp, zero_add]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg₂ (a.d i · • ·) (T.t j).1.symm (funext fun c => ((T.t j).2 c).symm))
include K
theorem subgroupInProof.idealSpan_4 (P : IsRegularIsAdicCompleteCondition p A) {x x' Y} (h : SubringSubtypeCondition_2 a (Ideal.span {(p : A)}) x x' Y) :
    SubringSubtypeCondition_2 b (Ideal.span {(p : A)}) (x.comp ι.toRingHom) (x'.comp ι.toRingHom) Y := fun φ₀ => by
  obtain ⟨φ, l⟩ := existsMatrixLift e T.m.1
  obtain ⟨φ', l'⟩ := existsMatrixLift e T.m.2
  have := pull K (phiReplace e T.m.1 l) K (phiReplace e T.m.2 l') isUnitOneDiagonal (T.filterInProof_4 φ φ') (factorialMemIdeal K.hp.1 K.hp.2 P) (h φ).1 (h φ)
  rw [matrixEqOne_4, matrixEqOne_4, inv_one, Matrix.one_mul, Matrix.mul_one] at this
  exact nilCons this _ _
theorem subgroupInProof.evalEqZero_3 (P : IsRegularIsAdicCompleteCondition p A) {φ : A →+* A} (l : Lift p φ) {G x k} (h : MatrixLiftCondition_3 a φ G x k) : MatrixLiftCondition_3 b φ G (x.comp ι.toRingHom) k := by
  obtain ⟨φ₀, l₀, h⟩ := h
  have q : ∀ f, ι (((ι.symm.toRingHom.comp φ₀).comp ι.toRingHom) f) = φ₀ (ι f) := fun f => ι.apply_symm_apply _
  generalize (ι.symm.toRingHom.comp φ₀).comp ι.toRingHom = φ' at q
  have l' : matrixInProof_3.Lift b φ' := fun f => by
    have := idealBound_4 ι.symm.toRingHom (Ideal.mem_map_of_mem _ (l₀ (ι f)))
    rwa [← q, ← map_pow, ← map_sub, show ∀ f, ι.symm.toRingHom (ι f) = f from ι.symm_apply_apply] at this
  have o := phiReplace e T.m.1 l₀
  have := famInProof_21 K o K (phiReplace e T.m.2 l') isUnitOneDiagonal (T.filterInProof_4 φ₀ φ') submoduleInProof_18.oneApplyNeAckMembership ⟨1, (show ι.toRingHom.comp φ' = φ₀.comp ι.toRingHom from RingHom.ext q) ▸
    K.ackMembership (phiReplace e T.m.2 l') (factorialMemIdeal K.hp.1 K.hp.2 o.pad.1) _, ((Matrix.one_mul _).trans (T.Φ φ₀ φ' l₀ q)).symm⟩
    ((Matrix.mul_one _).trans (by rw [matrixEqOne_4, Matrix.one_mul]; rfl)) le_rfl P l h
  exact ⟨φ', l', by rwa [matrixEqOne_4, Matrix.mul_one] at this⟩
end
variable (h3 : 3 < p) (G : TwoFamGenSymData e e.v.σ τ')
include G
theorem ringHomSubtypeEq : τ'.comp e.ι = e.ι.comp e.toRingHomSubtype := RingHom.ext fun _ => Subtype.ext ((G.co _).trans (e.hK.1 _).symm)
theorem mvPowerSeriesIdentity_16 (psImpl : PrimeLiftCondition) (K : submoduleSubmonoidEnd p e.H e.μ ⊤) (T : subgroupInProof u τ' ι) {r : subringPadicAlgCl e.toLoc} {P : Pt e} {h F f k} (m : ExistsSingleSubfieldCondition 𝒞 P.y y' u e.v.σ)
    (primeWittVector_2 : P.a ∈ existsSingle D p 3) (t : PrimeOverCondition a r P h F f k) : ∃ Q : Pt e, Q.a = u * P.a ∧ numberFieldHeight e.v.σ P Q ∧ PrimeOverCondition b r Q (h.map e.σ)
      (F.map (MvPowerSeries.map e.toRingHomSubtype)) (((MvPowerSeries.map e.toRingHomSubtype).comp f).comp ι.toRingHom) (k.map (MvPowerSeries.map e.toRingHomSubtype)) := by
  obtain ⟨⟨φ₀, l₀, t⟩, E, o, q⟩ := t
  obtain ⟨E', o', c, matrixInProof_8, z, oneMemPow, powBoundInProof⟩ := T.on _ _ _ _ _ o m expSym_3
  obtain ⟨isUnitDet_3, w, m, l⟩ := m
  have z := psImpl p 1 _ _ mvPolynomialIsHomogeneous r.finrankEqSubmodule.1.1 r.finrankEqSubmodule.1.2.1
  refine ⟨⟨y', u * P.a, _⟩, rfl, ⟨c, _, _, _, relativeInequalityAt (h := e.C (h * (k.map constantCoeff).map e.W.subtype)) matrixInProof_8
    (by rw [← q]; exact coprimeOneLeftAdjoinIff) primeWittVector_2 oneMemPow, relativeInequalityAt matrixInProof_8 coprimeOneLeftAdjoinIff (mulMemExistsSingle isUnitDet_3 primeWittVector_2) powBoundInProof, fun f => G.co _,
    y', w, u, _, m, l, coprimeOneLeftAdjoinIff⟩, T.evalEqZero_3 K z.2.2.1 (z.2.1 _ r.finrankEqSubmodule.1) ⟨φ₀, l₀, famInProof_31 t _ (integralBound psImpl mvPolynomialIsHomogeneous r.finrankEqSubmodule.1)⟩, E', ?_, ?_⟩
  · rwa [← RingHom.comp_assoc _ e.ι, ringHomSubtypeEq G] at o'
  · rw [matrixSuccEq, Matrix.map_mul]; rfl
include h3
theorem existsEtaleCoordinatesSubgroup (c : M.Coprime p) {a : EtaleCoordinates e.w 𝒞 e.s (3 * M)} (measureInProof_2 : a ∈ e.𝒜 _) (m : ExistsSingleSubfieldCondition 𝒞 y y' u e.v.σ) :
    ∃ (b : EtaleCoordinates e.w 𝒞 e.s (3 * M)) (ι : b.R ≃+* a.R), subgroupInProof u τ' ι := by
  obtain ⟨-, w, h, l⟩ := id m
  obtain ⟨b, submoduleInProof_8, ι, ⟨c₀, matrixInProof_8, j, s, s'⟩, t⟩ := e.matrixInProof_50.evalGtToSubring _ τ' _ _ _ w (.inl traceEqSum) G.co h a measureInProof_2
  have c' := (c3Impl h3).mul_left c
  have m' : 0 < 3 * M := Nat.pos_of_ne_zero fun z => (mvPolynomialIsHomogeneous (p := p)).ne_one (by simpa [z] using c')
  refine ⟨b, ι, ⟨measureInProof_2, submoduleInProof_8⟩, ⟨_, _, m⟩, fun i => ⟨(congrArg ι (s.1 i).1).symm.trans (s'.1 i).1,
    fun c => (congrArg ι ((s.1 i).2 c)).symm.trans ((s'.1 i).2 c)⟩, e.matrixInProof_50.iso _ a measureInProof_2 b submoduleInProof_8 c₀ matrixInProof_8 ι j s s', ?_⟩
  rintro x z E z' v o ⟨-, w', h', l'⟩ q
  obtain ⟨E', o'⟩ := t x z E z' w' o h' (expSym_12 m' c' (expSym_2 (l' _ m' c') (expSym_2 q (isSymmInProof (l _ m' c')))))
  have oneMemPow := subringSubtype_3 h3 (Dvd.intro M rfl) s'.2 o
  have powBoundInProof := subringSubtype_3 h3 (Dvd.intro M rfl) s.2 o'
  rw [Units.val_one, matrixEqOne_4, matrixEqOne_4, Matrix.one_mul] at oneMemPow powBoundInProof
  exact ⟨E', o', c₀, matrixInProof_8, _, oneMemPow, powBoundInProof⟩
variable (fn : YUCondition) (matrixInProof_26 : CoreConditionSpanInsertCondition) (c : M.Coprime p) {a a' b b' : EtaleCoordinates e.w 𝒞 e.s (3 * M)} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  (T : subgroupInProof u τ' ι) (T' : subgroupInProof u' τ' ι') (hExistsSingleMembership_2 : κ ∈ existsSingle D p 3)
include fn matrixInProof_26
theorem toSubmoduleFix (o : SingleLieSubalgebraCases e N α y) (m : ExistsSingleSubfieldCondition 𝒞 y z v e.v.σ) (m' : ExistsSingleSubfieldCondition 𝒞 (algebraicIndependentEqZero α y) z' v' e.v.σ) (q : matrixInProof_10 p β * v = v' * matrixInProof_10 p α) :
    SingleLieSubalgebraCases e N β z := by
  obtain ⟨d, β₀, hBij_2, θ, h, c, k, k', rfl, t, hMatrixIdentity_76, s, s', q'⟩ := o
  obtain ⟨w, toSubmoduleInProof_3⟩ := (e.oneLtLog.fix _ (.inl traceEqSum)).2
  obtain ⟨W, valueEqZero_52, l⟩ := G.isNonarchimedeanFactorial _ _ _ toSubmoduleInProof_3
  have maxInProof_2 : ExistsSingleSubfieldCondition 𝒞 D.y₀ D.y₀ W e.v.σ := ⟨valueEqZero_52, w, toSubmoduleInProof_3, l⟩
  have f := (bMemO t).mul ((bMemO e.oneLtLog.mulEqPow_2).pow N)
  rw [← mulIdentity_6, q', mulIdentity_6, matIdentity e.factorialBound.1.2.2 f.2.2] at m'
  obtain ⟨β₁, k₁, rfl, q₁⟩ := matrixIdentity_493 h3 fn k maxInProof_2 m
  obtain ⟨β₁', k₁', -, q₁'⟩ := matrixIdentity_493 h3 fn k' maxInProof_2 m'
  refine ⟨d, β₁, β₁', θ, h, c, k₁, k₁', rfl, t, hMatrixIdentity_76, s, s', matrixIdentity_52 (aEqB_35 h3 valueEqZero_52.1 ?_)⟩
  rw [matrixIdentity_17, matrixIdentity_17 β₁', mul_assoc, mul_assoc, q₁, ← matrixIdentity_694 h3 matrixInProof_26 e.tosubgroupInProof_12 maxInProof_2 f, ← mul_assoc, ← mul_assoc, q, q₁', mul_assoc, mul_assoc,
    ← matrixIdentity_17, ← matrixIdentity_17, q']
include c T T' hExistsSingleMembership_2
theorem existsToRingHom {ξ finiteIndexInProof Γ} (o : SingleLieSubalgebraCases e N α y) (t : ConstVarSaturationData e N a a' κ α y ξ finiteIndexInProof Γ) : ∃ β z, SingleLieSubalgebraCases e N β z ∧
    ConstVarSaturationData e N b b' (u' * κ * u⁻¹) β z ((τ'.comp ξ).comp ι.toRingHom) ((τ'.comp finiteIndexInProof).comp ι'.toRingHom) (Γ.map τ') := by
  obtain ⟨k, g, E, E', s, s', q⟩ := t
  obtain ⟨_, _, m₀⟩ := T.u0
  obtain ⟨_, _, m₀'⟩ := T'.u0
  have m0 : 0 < M := Nat.pos_of_ne_zero fun z => (mvPolynomialIsHomogeneous (p := p)).ne_one (by simpa [z] using c)
  obtain ⟨z, v, m, g1⟩ := G.natDegreeNeEval h3 m0 c m₀ (yMembership_3 (subringMatrix_2 s))
  obtain ⟨z', v', m', g2⟩ := G.natDegreeNeEval h3 m0 c m₀' (yMembership_3 (subringMatrix_2 s'))
  obtain ⟨β, hAddBoundIdentity, rfl, w⟩ := matrixIdentity_493 h3 fn k m m'
  obtain ⟨E₁, oneMemPow, c₁, matrixInProof_8, ζ, r1, r2⟩ := T.on _ _ _ _ _ s m g1
  obtain ⟨E₂, powBoundInProof, c₂, mc', ζ', addBound, zMod_4⟩ := T'.on _ _ _ _ _ s' m' g2
  have n0 : (p : ℂ) ^ (2 * N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (mvPolynomialIsHomogeneous (p := p)).ne_zero)
  refine ⟨β, z, toSubmoduleFix h3 G fn matrixInProof_26 o m m' w, hAddBoundIdentity, ?_, E₁, E₂, oneMemPow, powBoundInProof, ?_⟩
  · have i := iffSubZeroCastOne.1 m.1.2.2
    have := expSym_7 (iffSubZeroCastOne.1 m₀.1.2.2) (mulSubZeroLeOne i (isSymmInProof g1))
    rw [mul_assoc, mulEqOne_4 h3 m₀.1.1, mulEqOne_5 h3 m.1.1, mul_one, one_mul] at this
    rw [← mul_one (matrixInProof_10 p β), ← mulEqOne_4 h3 m.1.1, ← mul_assoc, w]
    exact expSym_2 (expSym_7 i (expSym_2 (mulSubZeroLeOne (fun _ => existsSingleNormNonneg m'.1) g) (expSym_7 (fun _ => existsSingleNormNonneg hExistsSingleMembership_2) g2)))
      (mulSubZeroLeOne (fun _ => existsSingleNormNonneg (mulMemExistsSingle m₀'.1 hExistsSingleMembership_2)) this)
  rw [G.sg c₁ matrixInProof_8 c₂ mc' _ α β ζ ζ' y z v v' E E' E₁ E₂ (((p : ℂ) ^ (2 * N))⁻¹ • Γ.map e.w.V.subtype) k r1 addBound m m' w r2 zMod_4
    (by rw [Matrix.smul_mul, ← q, inv_smul_smul₀ n0]), ← Matrix.smul_mul]
  refine congrArg (· * E₁) (Matrix.ext fun i j => ?_)
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_inv₀, map_pow, map_natCast, mul_inv_cancel_left₀ n0]
  exact (G.co _).symm
theorem toRingHomInProof_3 (bij : Function.Bijective e.toRingHomSubtype) {j : e.W →+* A} {s : A →+* A} (q : s.comp j = j.comp e.toRingHomSubtype) {x x' Γ}
    (h : matrixPowerSeries e N a a' κ j x x' Γ) :
    matrixPowerSeries e N b b' (u' * κ * u⁻¹) j ((s.comp x).comp ι.toRingHom) ((s.comp x').comp ι'.toRingHom) (Γ.map s) := fun i f hf => by
  have z : e.toRingHomSubtype.comp (RingEquiv.ofBijective _ bij).symm.toRingHom = .id _ :=
    RingHom.ext (RingEquiv.ofBijective _ bij).apply_symm_apply
  generalize (RingEquiv.ofBijective _ bij).symm.toRingHom = σ at z
  rw [← mvPolynomialEqToRingHom (σ := σ) (by rw [q, RingHom.comp_assoc, z]; rfl), ← map_natCast s, ← map_pow]
  refine map_dvd s (h i _ fun α y ξ finiteIndexInProof Γ' o t => ?_)
  obtain ⟨β, y', o', t'⟩ := existsToRingHom h3 G fn matrixInProof_26 c T T' hExistsSingleMembership_2 o t
  obtain ⟨w, d⟩ := hf _ _ _ _ _ o' t'
  rw [← mvPolynomialEqToRingHom (σ := σ) (by rw [ringHomSubtypeEq G, RingHom.comp_assoc, z]; rfl)] at d
  refine ⟨⟨e.v.σ.symm w, (e.valuationLePow_2 _).2 (by rw [← G.nu, RingEquiv.apply_symm_apply]; exact (e.valuationLePow_2 _).1 w.2)⟩,
    Subtype.ext (e.v.σ.injective ?_)⟩
  rw [← G.co, d]
  simp
omit h3 G fn matrixInProof_26 c T T' hExistsSingleMembership_2
theorem selSubmodule (fn : YUCondition) (matrixInProof_26 : CoreConditionSpanInsertCondition) (elimBound : SubringCountableCondition) (psImpl : PrimeLiftCondition) (ty : PointsUniformCondition) (nat : MatrixConditionMatrixCondition) (idealIdentity : ValuationConditionInlCondition) (grp : AddSubgroupMatrixCondition) (selGrp : RelativeInequalityAtSubringCondition) :
    MvPolynomialCondition_13 := fun D 𝒞 g selImpl => by
  obtain ⟨c1, -, K⟩ := submoduleInProof_18.subfieldInProof_5 ty nat idealIdentity _ _ g.H g.hH.1
  obtain ⟨c2, -, grp⟩ := grp D 𝒞 g selImpl
  obtain ⟨c3Impl, -, selGrp⟩ := selGrp D 𝒞 g selImpl
  refine ⟨c1 + c2 + c3Impl + 1, by omega, fun p _ e he hc r N 𝔞 P Q P' Q' ⟨⟨k, k1Impl, k2Impl, k3⟩, ⟨k', k4, k5, k6⟩, st⟩ countablePolynomial countableAlgebraicNumbers => ?_⟩
  replace grp := (grp p e he (by omega)).2.2.2.1
  replace selGrp := fun P => (selGrp p e he (by omega) 1 P).2
  subst he
  replace K := K ⊤ p e.μ mvPolynomialIsHomogeneous (by omega) (submoduleInProof_18.eNNRealLeMul e.tosubmoduleInProof_7)
  have h3 := K.hp.2
  simp only [pow_one] at selGrp
  obtain ⟨τ', G⟩ := (powEqAlgebraMap h3 fn grp).1
  have bij := (elimBound.2 p e.toLoc).2.2.2.2.1
  refine ⟨⟨_, _, _, _, _, _, toLocMvPowerSeries psImpl bij 𝔞.ok⟩, rfl, rfl, ⟨_, subalgebraMembership_2 (.inr rfl) k1Impl, kerRange k2Impl e.σ.toRingHom,
    ?_⟩, ⟨_, subalgebraMembership_2 (.inr rfl) k4, kerRange k5 e.σ.toRingHom, ?_⟩, fun M c => ?_⟩
  · have := (selGrp P P' countablePolynomial).2.2.2.2 _ _ k3
    rwa [Matrix.map_mul] at this
  · have := (selGrp Q Q' countableAlgebraicNumbers).2.2.2.2 _ _ k6
    rwa [Matrix.map_mul, succLocEq] at this
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, measureInProof_2, ma', primeWittVector_2, hExistsSingleMembership, f, k, f', k', rfl, rfl, t, t', x, Y, ty, ψ⟩ := st M c
  obtain ⟨y, u, m⟩ := G.ex (t.2.elim fun _ o => yMembership_3 (subringMatrix_2 o.1))
  obtain ⟨y', u', m'⟩ := G.ex (t'.2.elim fun _ o => yMembership_3 (subringMatrix_2 o.1))
  obtain ⟨b, ι, T⟩ := existsEtaleCoordinatesSubgroup h3 G (c.pow_left 2) measureInProof_2 m
  obtain ⟨b', ι', T'⟩ := existsEtaleCoordinatesSubgroup h3 G (c.pow_left 2) ma' m'
  obtain ⟨P₂, a1, j1Impl, t1⟩ := mvPowerSeriesIdentity_16 G psImpl K T m primeWittVector_2 t
  obtain ⟨Q₂, a2, j2Impl, t2⟩ := mvPowerSeriesIdentity_16 G psImpl K T' m' hExistsSingleMembership t'
  obtain ⟨s, s1, -⟩ := r.sg
  have q := integralBound psImpl mvPolynomialIsHomogeneous r.finrankEqSubmodule.1
  rw [succLocEq, ← ofRealIdentity_4 _ (powIdentity_84 q N)] at t2
  have ψ' := toRingHomInProof_3 h3 G fn matrixInProof_26 (c.pow_left 2) T T' (mulMemExistsSingle hExistsSingleMembership (existsSingleMembership h3 primeWittVector_2)) bij (s := s) (by
    rw [← RingHom.comp_assoc, s1]; exact RingHom.ext fun w => congrArg r.ι (map_C _ _)) ψ
  have ty' := T'.idealSpan_4 K r.ringHomDFunLike.1 fun φ => idealSpan_5 s (ty φ) (idealBound_4 s)
  obtain ⟨_, -, z, -⟩ := t'.1
  rw [← RingHom.comp_assoc _ r.ι, s1] at ψ' ty'
  rw [Matrix.map_mul, ofRealIdentity_4 _ s1, Matrix.map_mul (f := MvPowerSeries.map e.toRingHomSubtype), Matrix.map_mul (f := MvPowerSeries.map e.toRingHomSubtype),
    evalIff_3 (analyticAtGtDet z), succMatrixEq q] at ψ'
  refine ⟨P₂, Q₂, b, b', _, _, ((selGrp P P' countablePolynomial).1 _ _ j1Impl).1 e1, ((selGrp Q Q' countableAlgebraicNumbers).1 _ _ j2Impl).1 e2, T.m.2, T'.m.2, a1 ▸ mulMemExistsSingle m.1 primeWittVector_2,
    a2 ▸ mulMemExistsSingle m'.1 hExistsSingleMembership, _, _, _, _, rfl, rfl, t1, t2, _, _, ty', ?_⟩
  rw [a1, a2, Matrix.mul_inv_rev, ← mul_assoc, mul_assoc u']
  exact ψ'

end PureShimura.PadicFrobenius.Y
