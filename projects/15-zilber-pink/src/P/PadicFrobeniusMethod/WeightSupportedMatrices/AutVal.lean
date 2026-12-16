import P.PadicFrobeniusMethod.WeightSupportedMatrices.InvLeOneSubLeAdd
import P.PadicFrobeniusMethod.SenTheory.ProveClosedDistanceConstraints
import P.PadicFrobeniusMethod.WeightSupportedMatrices.ArithmeticAction
import P.PadicFrobeniusMethod.WeightSupportedMatrices.PadicIntNormSumLeOfForallLeOfNonneg

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace PureShimura.PadicPlaces.idealMvPolynomial_6
open Matrix MvPolynomial Filter IsLocalRing
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero EtaleCoordinates DomIsDomainIsUnitSubringData valuationSubringInProof DepTauCardDepData Lift)
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} [hp : Fact p.Prime] (u : mvPolynomialInProof_6 p)

theorem valuationEqOne_3 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)
theorem powIff_26 {x : u.W} {n : ℕ} : (p : u.W) ^ n ∣ x ↔ u.v.ν x ≤ (p : ℝ)⁻¹ ^ n := by
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ ^ n := pow_pos (inv_pos.2 (Nat.cast_pos.2 u.v.hp.1.pos)) n
  have e : u.v.ν (p ^ n) = (p : ℝ)⁻¹ ^ n := by rw [map_pow, u.v.hp.2]
  refine ⟨fun ⟨y, k⟩ => ?_, fun h => ⟨⟨x / p ^ n, (u.hW _).2 ⟨div_mem ((u.hW x).1 x.2).1 (pow_mem (natCast_mem _ p) n), by
    rwa [map_div₀, e, div_le_one p0]⟩⟩, Subtype.ext (mul_div_cancel₀ x.1 (pow_ne_zero n (Nat.cast_ne_zero.2 u.v.hp.1.ne_zero))).symm⟩⟩
  rw [show x.1 = p ^ n * y from congrArg Subtype.val k, map_mul, e]
  exact mul_le_of_le_one_right p0.le ((u.hW y).1 y.2).2
theorem isAdicCompleteIdeal_6 : IsAdicComplete (Ideal.span {(p : u.W)}) u.W := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 p.cast_nonneg) (valuationEqOne_3 (p := p))
  simp only [aevalIdentity_5, powIff_26, sub_zero, AddSubgroupClass.coe_sub]
  refine ⟨fun x h => Subtype.ext (u.v.ν.eq_zero.1 ((ge_of_tendsto' t h).antisymm (u.v.ν.nonneg _))), fun f h => ?_⟩
  obtain ⟨a, l, k⟩ := u.tendstoGtCompletion (fun n => f n) (squeeze_zero (fun _ => u.v.ν.nonneg _) (fun n => (u.v.ν.map_sub _ _).trans_le
    (h n.le_succ)) t)
  have b : ∀ n, u.v.ν (f n - a) ≤ (p : ℝ)⁻¹ ^ n := fun n => (ge_of_tendsto (l.const_add _) ((eventually_ge_atTop n).mono fun m e =>
    (u.v.ν.sub_le _ (f m) a).trans (add_le_add (h e) le_rfl))).trans_eq (add_zero _)
  refine ⟨⟨a, (u.hW a).2 ⟨k fun i => ((u.hW _).1 (f i).2).1, ?_⟩⟩, b⟩
  rw [← sub_add_cancel a (f 0)]
  exact (u.v.sumLeMul _ _).trans (max_le ((u.v.ν.map_sub _ _).trans_le ((b 0).trans_eq (pow_zero _))) ((u.hW _).1 (f 0).2).2)
theorem w1Impl {x : u.W} : (p : u.W) ∣ x ↔ u.v.ν x < 1 := by
  rw [← pow_one (p : u.W), powIff_26, pow_one]
  exact ⟨fun h => h.trans_lt valuationEqOne_3, u.existsMvPolynomialTotalDegree.1 _ ((u.hW x).1 x.2).1⟩
def jW : ℤ_[p] →+* u.W := (u.j.comp PadicInt.Coe.ringHom).codRestrict u.W fun a =>
  (u.hW _).2 ⟨(u.hj _).1, (u.hj _).2.trans_le a.2⟩
variable {u} {u' : mvPolynomialInProof_6 p} {w : valuationSubringInProof p}
def iVImpl (e : submoduleInProof_12 u w) : u.W →+* w.V := u.W.subtype.codRestrict w.V fun a => (e _).2 ((u.hW _).1 a.2).2
theorem idealEquivResidueField (e : submoduleInProof_12 u w) : Nonempty ((u.W ⧸ Ideal.span {(p : u.W)}) ≃+* ResidueField w.V) := by
  refine ⟨(Ideal.quotEquivOfEq (Ideal.ext fun x => ?_)).trans
    (RingHom.quotientKerEquivOfSurjective (f := (residue w.V).comp (iVImpl e)) fun r => ?_)⟩
  · exact Ideal.mem_span_singleton.trans ((w1Impl u).trans ((A.valuationStrictBound_2 e).symm.trans (isLocalRingIffValuation (iVImpl e x))))
  · obtain ⟨a, rfl⟩ := residue_surjective r
    obtain ⟨b, m, l⟩ := u.existsMvPolynomialTotalDegree.2 a ((e _).1 a.2)
    have t : b ∈ u.W := (u.hW b).2 ⟨m, (e _).1 (by simpa using sub_mem a.2 ((e _).2 l.le))⟩
    exact ⟨⟨b, t⟩, (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((isLocalRingIffValuation (a - iVImpl e ⟨b, t⟩)).1 ((A.valuationStrictBound_2 e).2 l)))).symm⟩
def restrictSubsemiringDep {τ : valuationSubringArithmeticAction} (h : subsemiringDep u u' τ) : u.W ≃+* u'.W := τ.restrict u.W u'.W fun x => by rw [u.hW, u'.hW, h.1, h.2]
theorem subsemiringDep_28 {σ : valuationSubringArithmeticAction} (h : σ ∈ u.G ∅) : subsemiringDep u u σ :=
  ⟨h.1, fun a => ⟨fun m => σ.injective (h.2.1 _ m) ▸ m, fun m => (h.2.1 a m).symm ▸ m⟩⟩
def UnivImageCondition (u u' : mvPolynomialInProof_6 p) : Prop := ∀ b, IsAlgebraic ℚ (u.j b) → u'.j b = u.j b
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData}
theorem existsDenCast (fn : YUCondition) {d α τ y y₁ y₂} {a a' : FlipCondition D.n ℤ_[p]} (hk : DenEqvCondition D D d α) (i : NonunitsCondition D α) (m : intermediateFieldMatrix C τ y y₁ a)
    (m' : intermediateFieldMatrix C τ (algebraicIndependentEqZero α y) y₂ a') (un : IsUnit (evalEqFderivGt a)) (k : NonunitsCondition D (evalEqFderivGt a)) (k' : NonunitsCondition D (evalEqFderivGt a')) :
    ∃ β, DenEqvCondition D D d β ∧ NonunitsCondition D β ∧ y₂ = algebraicIndependentEqZero β y₁ := by
  obtain ⟨d0, h, α', h', e, -, den⟩ := hk
  obtain ⟨v, m, c⟩ := m
  obtain ⟨v', m', c'⟩ := m'
  obtain ⟨β, b, ⟨n, A, B, n0, l1, l2Impl, l⟩, q⟩ := fn D D C C τ α y y₁ y₂ v v' h m m'
  have t : α'.map (Rat.cast : ℚ → ℝ) *ᵥ algebraicIndependentEqZero α y = y := by
    rw [algebraicIndependentEqZero, mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  obtain ⟨β', b', ⟨n', A', B', hValueNeZero_40, hLogNonnegIdentity, hOutIdentity, l'⟩, -⟩ := fn D D C C τ α' _ y₂ y₁ v' v h' m' (t.symm ▸ m)
  have r := algebraMapIdentity_183 n0 l1 l2Impl l c c'
  have r' := algebraMapIdentity_183 hValueNeZero_40 hLogNonnegIdentity hOutIdentity l' c' c
  have o : β' * β = 1 := Matrix.map_injective (algebraMap ℚ ℚ_[p]).injective (un.mul_right_cancel (by
    show (β' * β).map _ * a.map _ = (1 : FlipCondition D.n ℚ).map _ * a.map _
    rw [Matrix.map_mul, mul_assoc, ← r, ← mul_assoc, ← r', mul_assoc, ← Matrix.map_mul, e,
      Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul]))
  obtain ⟨I, -, hI⟩ := C.inv _ _ _ _ m
  obtain ⟨I', -, hI'⟩ := C.inv _ _ _ _ m'
  exact ⟨β, ⟨d0, b, β', b', o, mul_eq_one_comm.1 o, fun i j => ⟨denEqOne n0 l1 l2Impl (l n n0) (hI n n0) (fun i j => (den i j).1) i j,
    denEqOne hValueNeZero_40 hLogNonnegIdentity hOutIdentity (l' n' hValueNeZero_40) (hI' n' hValueNeZero_40) (fun i j => (den j i).2) j i⟩⟩,
    fun Q hQ => subalgebraInProof.factorialBoundCut un (k Q hQ) (k' Q hQ) (i Q hQ) r, q⟩
variable (C) (S : mvPolynomialInProof_6 p → (valuationSubringArithmeticAction → FlipCondition D.n ℤ_[p]) → FlipCondition D.n ℂ) (Q : MvPolynomial (Fin D.n) ℚ)
structure EncArrTopEncData (z : ℂ) : Prop where
  al : IsAlgebraic ℚ z
  subringInProof_18 : ∀ F : Subfield ℂ, z ∈ F → C.ζ 3 ∈ F
  matrixInProof_6 : ∀ (τ : valuationSubringArithmeticAction) y y' v, τ z = z → C.SrcTgtCoreConditionToRData τ y y' v → ∃ a : FlipCondition D.n ℤ_[p], intermediateFieldMatrix C τ y y' a ∧ IsUnit (evalEqFderivGt a) ∧ NonunitsCondition D (evalEqFderivGt a)
  ex : ∀ (u : mvPolynomialInProof_6 p) y, RationalPointInProof C u.K y → ∃! θ, Val C S u y θ
  m1 : ∀ (u u' : mvPolynomialInProof_6 p) τ y y' θ θ' (a : FlipCondition D.n ℤ_[p]), subsemiringDep u u' τ → intermediateFieldMatrix C τ y y' a → NonunitsCondition D (evalEqFderivGt a) → Val C S u y θ → Val C S u' y' θ' →
    aeval θ' Q = τ (aeval θ Q)
  prodEqMul : ∀ (u : mvPolynomialInProof_6 p) j α y θ θ', DenEqvCondition D D (p ^ j) α → NonunitsCondition D α → Val C S u y θ → Val C S u (algebraicIndependentEqZero α y) θ' → aeval θ' Q = aeval θ Q
  maxLeMaxRightMap : ∀ (u : mvPolynomialInProof_6 p) y θ i (η : ℝ), Val C S u y θ → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' θ', Val C S u y' θ' →
    (∀ j, u.v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → u.v.ν (aeval θ' Q - aeval θ Q) < η
  axImpl : ∀ (u : mvPolynomialInProof_6 p) a, ((∀ σ ∈ u.G ∅, σ a = a) → a ∈ u.K) ∧ (a ∈ u.K → u.v.σ a = a → a ∈ u.j.range)
def subringInProof_34 (u : mvPolynomialInProof_6 p) (v : Fin (C.r 3) → ℂ) (q : ℂ) : Prop := ∃ y θ, Pt C y v ∧ Val C S u y θ ∧ q = aeval θ Q
variable {C S Q} {z : ℂ}
theorem EncArrTopEncData.pm (X : EncArrTopEncData C S Q z) {τ : valuationSubringArithmeticAction} (h : τ z = z) {y y' v v'} (a : Pt C y v) (a' : Pt C y' v') (e : ∀ j, τ (v j) = v' j) :
    ∃ a : FlipCondition D.n ℤ_[p], intermediateFieldMatrix C τ y y' a ∧ IsUnit (evalEqFderivGt a) ∧ NonunitsCondition D (evalEqFderivGt a) :=
  (a.logLeLogHeight a' (X.subringInProof_18 (RingHom.eqLocusField τ.toRingHom (RingHom.id ℂ)) h) e).elim fun v => X.matrixInProof_6 τ y y' v h
theorem EncArrTopEncData.valuationStrictBound (X : EncArrTopEncData C S Q z) {τ : valuationSubringArithmeticAction} (i : subsemiringDep u u' τ) (h : τ z = z) {v v' q q'} (e : ∀ j, τ (v j) = v' j) (a : subringInProof_34 C S Q u v q)
    (a' : subringInProof_34 C S Q u' v' q') : q' = τ q := by
  obtain ⟨y, θ, a, b, rfl⟩ := a
  obtain ⟨y', θ', a', b', rfl⟩ := a'
  obtain ⟨g, m, -, k⟩ := X.pm h a a' e
  exact X.m1 u u' τ y y' θ θ' g i m k b b'
theorem EncArrTopEncData.val (X : EncArrTopEncData C S Q z) (h : z ∈ u.K) {y v} (a : Pt C y v) (e : ∀ j, v j ∈ u.K) : ∃ θ, Val C S u y θ :=
  (X.ex u y ⟨a.1, X.subringInProof_18 _ h, fun i j => by
    have := a.evalLePow j i
    rw [rtImpl] at this
    rw [this]; exact div_mem (e i) (e j)⟩).exists
variable {s : DepTauCardDepData} {K : IntermediateField ℚ ℂ} {N : ℕ} {𝒢 : Set (DomIsDomainIsUnitSubringData C s K N)} {𝔱 : CoeffConstantZeroCondition D.n} {𝒜 : Set (EtaleCoordinates w C s 3)}
  (A : InsertRangeCondition 𝒢 𝔱 𝒜) (finrankEqSubmodule : submoduleInProof_12 u w) (hK : ∀ a ∈ K, a ∈ u.j.range) {b : EtaleCoordinates w C s 3} (hb : b ∈ 𝒜) {g : DomIsDomainIsUnitSubringData C s K N} {ι : g.R →+* b.R}
  (inrLeValuation : SubringSubtypeCondition b g ι)
include A finrankEqSubmodule hK hb inrLeValuation
theorem InsertRangeCondition.pts (elimMono : UnivImageCondition u u') (x : b.R →+* u'.W) : ∃ y E, g.subringInProof_3 (u'.W.subtype.comp (x.comp ι)) y E := (g.all _).2 fun a => by
  obtain ⟨β, e⟩ := hK _ (a : K).2
  have v : ∀ ξ : b.R →+* w.V, (ξ (ι (g.o a)) : ℂ) = u.j β := fun ξ => by
    obtain ⟨y, E, o⟩ := A.all b hb ξ
    exact ((g.all _).1 ⟨y, inrLeValuation ξ y E o⟩ a).trans e.symm
  haveI := A.dom b hb
  obtain ⟨ξ, -⟩ := A.subringEqOne hb (r := 1) fun h => one_ne_zero ((map_one _).symm.trans (matrixIdentity_91.2 h))
  let α : ℤ_[p] := ⟨β, (u.hj β).2.symm.trans_le ((congrArg u.v.ν (v ξ)).symm.trans_le ((finrankEqSubmodule _).1 (ξ _).2))⟩
  have := coeffEqSupport (isAdicCompleteIdeal_6 u') (jW u') (α := α) (r := ι (g.o a)) (fun n => A.powDvdR hb n fun ξ => by
    have t := map_dvd ((iVImpl finrankEqSubmodule).comp (jW u)) (Ideal.mem_span_singleton.1 (α.appr_spec n))
    rw [map_pow, map_natCast, map_sub, map_natCast, dvd_sub_comm] at t
    rwa [map_sub, map_natCast, show ξ (ι (g.o a)) = (iVImpl finrankEqSubmodule).comp (jW u) α from Subtype.ext (v ξ)]) x
  have al : IsAlgebraic ℚ ((a : K) : ℂ) := ((a.isIntegral_coe.tower_top (A := ℚ)).isAlgebraic).algHom K.val
  exact (congrArg Subtype.val this).trans ((elimMono β (e.symm ▸ al)).trans e)
variable (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (padDom : SubmoduleIsDomainCondition) (fn : YUCondition) {α : ℤ_[p]} (X : EncArrTopEncData C S Q (u.j α)) {φ : b.R →+* b.R} {δ : FlipCondition D.n ℚ} {n : ℕ}
  (natDegreeEqQ : Lift b φ) (hk : DenEqvCondition D D (p ^ n) δ) (nonunitsCondition_3 : NonunitsCondition D δ)
  (primrecSucc : ∀ x y E, b.subringInProof_3 x y E → ∃ γ ∈ D.subMembership 3, ∃ E', b.subringInProof_3 (x.comp φ) (algebraicIndependentEqZero δ (arithmeticAction γ y)) E')
include aut padDom fn X hk nonunitsCondition_3 primrecSucc
omit hK in
theorem InsertRangeCondition.qIdentity (elimMono : UnivImageCondition u u') (x : b.R →+* u'.W) (ijImpl : ∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) {q q'}
    (a : subringInProof_34 C S Q u' (fun l => x (ι (g.f l))) q) (a' : subringInProof_34 C S Q u' (fun l => x (φ (ι (g.f l)))) q') : q' = q := by
  obtain ⟨y, θ, a, v, rfl⟩ := a
  obtain ⟨y', θ', a', v', rfl⟩ := a'
  haveI := A.dom b hb
  haveI := PureShimura.SenOperators.G.isDiscreteValuationRingInProof_3 u
  obtain ⟨l1, l2Impl⟩ := padDom p u w finrankEqSubmodule _ b.R b.t ⟨b.aevalMemSubmodule_2, b.tendstoGtCompletion⟩ (A.dom b hb) b.etaleLam
  obtain ⟨ξ, -⟩ := A.subringEqOne hb (r := 1) fun h => one_ne_zero ((map_one _).symm.trans (matrixIdentity_91.2 h))
  obtain ⟨ξ, m, -⟩ := l1 ((residue w.V).comp ξ)
  obtain ⟨F, -, hF⟩ := l2Impl ((w.V.subtype.comp ξ).codRestrict u.W fun r => (u.hW _).2 ⟨m r, (finrankEqSubmodule _).1 (ξ r).2⟩)
  obtain ⟨r₀, h₀⟩ := eMembership_3 b.tendstoGtCompletion α
  let r : Option (Fin (C.r 3) ⊕ Fin (C.r 3)) → b.R := fun o => o.elim r₀ (Sum.elim (fun l => ι (g.f l)) fun l => φ (ι (g.f l)))
  obtain ⟨ξ, h⟩ := aevalIff_23 ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (PureShimura.SenOperators.G.irreducibleAssociated u).1) (isAdicCompleteIdeal_6 u) (jW u)
    (fun _ _ e => Subtype.ext (u.j.injective (congrArg Subtype.val e))) b.tendstoGtCompletion F hF fun P : MvPolynomial _ ℤ => aeval r P
  obtain ⟨τ, t⟩ := existsAevalToRingHom (fun L c => (aut L c).1) r (u.W.subtype.comp ξ) (u'.W.subtype.comp x) (fun P e => h P (Subtype.ext e))
    (Subtype.val_injective.comp ((injective_iff_map_eq_zero x).2 fun r e => by_contra fun n => by
      obtain ⟨k, r', rfl, d⟩ := cardEqAlgebraMap b.tendstoGtCompletion n
      rw [map_mul, map_pow, map_natCast, mul_eq_zero, or_iff_right (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))] at e
      exact d (ijImpl _ (e.symm ▸ dvd_zero _))))
  have tendstoGtAtTop_2 : τ (u.j α) = u.j α := (congrArg (fun a : u.W => τ a) (coeffEqSupport (isAdicCompleteIdeal_6 u) (jW u) h₀ ξ)).symm.trans ((t none).trans
    ((congrArg Subtype.val (coeffEqSupport (isAdicCompleteIdeal_6 u') (jW u') h₀ x)).trans (elimMono _ X.al)))
  obtain ⟨y₀, E, o⟩ := A.all b hb ((iVImpl finrankEqSubmodule).comp ξ)
  obtain ⟨γ, hγ, E', o'⟩ := primrecSucc _ _ _ o
  obtain ⟨c, m, un, k⟩ := X.pm tendstoGtAtTop_2 ((existsValuationSubringAlgebraMap inrLeValuation.isTranscendenceBasisEqTrdeg o).arithmeticActionImpl hγ) a fun l => t (some (.inl l))
  obtain ⟨c', m', -, k'⟩ := X.pm tendstoGtAtTop_2 (existsValuationSubringAlgebraMap inrLeValuation.isTranscendenceBasisEqTrdeg o') a' fun l => t (some (.inr l))
  obtain ⟨β, h1, h2, rfl⟩ := existsDenCast fn hk nonunitsCondition_3 m m' un k k'
  exact X.prodEqMul u' n β y θ θ' h1 h2 v v'
include natDegreeEqQ
theorem InsertRangeCondition.overEqLift (elimMono : UnivImageCondition u u') (x₀ : b.R →+* u'.W) (ijImpl : ∀ r, (p : u'.W) ∣ x₀ r → (p : b.R) ∣ r) : ∃ q : ℚ_[p],
    ∀ x : b.R →+* u'.W, (∀ f, (p : u'.W) ∣ x f - x₀ f) → ∀ q', subringInProof_34 C S Q u' (fun l => x (ι (g.f l))) q' ↔ q' = u'.j q := by
  have mulMemAdjoin : u'.j α = u.j α := elimMono _ X.al
  have hKMembership_4 : u.j α ∈ u'.K := mulMemAdjoin ▸ (u'.hj _).1
  have polynomialMvPolynomial_3 : ∀ x : b.R →+* u'.W, ∃ q, subringInProof_34 C S Q u' (fun l => x (ι (g.f l))) q := fun x => by
    obtain ⟨y, E, o⟩ := A.pts finrankEqSubmodule hK hb inrLeValuation elimMono x
    obtain ⟨θ, v⟩ := X.val hKMembership_4 (aevalIffEval_2 o) fun j => ((u'.hW _).1 (x _).2).1
    exact ⟨_, y, θ, aevalIffEval_2 o, v, rfl⟩
  have one : ∀ x : b.R →+* u'.W, (x (ι (g.f g.i)) : ℂ) = 1 := fun x => by
    obtain ⟨y, E, o⟩ := A.pts finrankEqSubmodule hK hb inrLeValuation elimMono x
    exact ((baseThreePosMem o).2.2 _).trans (div_self (baseThreePosMem o).2.1)
  choose a ha using polynomialMvPolynomial_3
  have fractionRingMvPolynomial_13 : subsemiringDep u' u' u'.v.σ := ⟨fun a => (u'.v.fr a).1, u'.traceEqSum⟩
  have wittVector_4 : u'.v.σ (u.j α) = u.j α := mulMemAdjoin ▸ PadicPlaces.A.subEqZeroEqZeroEq u' u' u'.v.σ.toRingHom fractionRingMvPolynomial_13.1 _
  obtain ⟨c1, c2⟩ := idealMvPolynomial_6.overEqLift (isAdicCompleteIdeal_6 u') (restrictSubsemiringDep fractionRingMvPolynomial_13) (fun a => (w1Impl u').2 ((u'.v.fr a).2 ((u'.hW _).1 a.2).2)) φ
    (fun f => Ideal.mem_span_singleton.1 (natDegreeEqQ f)) u'.v.ν u'.v.σ fractionRingMvPolynomial_13.1 a x₀ (fun x h => (X.valuationStrictBound fractionRingMvPolynomial_13 wittVector_4
      (fun l => congrArg Subtype.val ((restrictSubsemiringDep fractionRingMvPolynomial_13).apply_symm_apply (x (φ (ι (g.f l))))))
      (ha (((restrictSubsemiringDep fractionRingMvPolynomial_13).symm.toRingHom.comp x).comp φ)) (ha (x.comp φ))).symm.trans
      (A.qIdentity finrankEqSubmodule hb inrLeValuation aut padDom fn X hk nonunitsCondition_3 primrecSucc elimMono x (fun r d => ijImpl r (by simpa using d.sub (h r))) (ha x) (ha (x.comp φ))))
    fun x η h => by
      obtain ⟨y, θ, pt, v, e⟩ := ha x
      obtain ⟨ε, e0, H⟩ := X.maxLeMaxRightMap u' y θ g.i η v (fun n => by simpa [rtImpl, n, one] using pt.evalLePow g.i g.i) h
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one e0 (valuationEqOne_3 (p := p))
      refine ⟨N, fun x' d => ?_⟩
      obtain ⟨y', θ', pt', v', e'⟩ := ha x'
      rw [e, e']
      refine H y' θ' v' fun j => ?_
      have t := pt.evalLePow g.i j
      have t' := pt'.evalLePow g.i j
      simp only [rtImpl, one, div_one] at t t'
      rw [t, t']
      exact ((powIff_26 u').1 (d _)).trans_lt hN
  obtain ⟨q, hq⟩ := (X.axImpl u' _).2 ((X.axImpl u' _).1 fun σ h => (X.valuationStrictBound (subsemiringDep_28 h) (h.2.1 _ hKMembership_4)
    (fun l => h.2.1 _ ((u'.hW _).1 (x₀ _).2).1) (ha x₀) (ha x₀)).symm) c2
  refine ⟨q, fun x h q' => ?_⟩
  rw [hq, ← c1 x h]
  exact ⟨X.valuationStrictBound (τ := RingEquiv.refl ℂ) ⟨fun _ => rfl, fun _ => Iff.rfl⟩ rfl (fun _ => rfl) (ha x), fun e => e ▸ ha x⟩
theorem InsertRangeCondition.aevalIdentity (uSInProof : UMvPolynomialCondition) (e : PowerSeries u.W →+* ℂ) : ∃ q : ℚ_[p], ∀ (u' : mvPolynomialInProof_6 p) s' (x : b.R →+* u'.W) q', MvPolynomialAevalCondition_7 u e u' s' →
    UnivImageCondition u u' → (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) → subringInProof_34 C S Q u' (fun l => x (ι (g.f l))) q' → q' = u'.j q := by
  by_cases h : ∃ (u₁ : mvPolynomialInProof_6 p) (s₁ : ℂ →+* ℂ) (x₁ : b.R →+* u₁.W), MvPolynomialAevalCondition_7 u e u₁ s₁ ∧ UnivImageCondition u u₁ ∧ ∀ r, (p : u₁.W) ∣ x₁ r → (p : b.R) ∣ r
  swap
  · exact ⟨0, fun u' s' x _ a b c => absurd ⟨u', s', x, a, b, c⟩ h⟩
  obtain ⟨u₁, s₁, x₁, g₁, a₁, i₁⟩ := h
  obtain ⟨q, hq⟩ := A.overEqLift finrankEqSubmodule hK hb inrLeValuation aut padDom fn X natDegreeEqQ hk nonunitsCondition_3 primrecSucc a₁ x₁ i₁
  refine ⟨q, fun lamSubmodule s₂ x₂ q' g₂ a₂ i₂ v => ?_⟩
  obtain ⟨_, etaleLam, -⟩ := b.etaleLam
  obtain ⟨m, t, ht⟩ := rangeEqTop etaleLam
  choose r hr using fun i => Ideal.Quotient.mk_surjective (t i)
  have key : ∀ (u' : mvPolynomialInProof_6 p) (x : b.R →+* u'.W), (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) → ∀ h : MvPolynomial (Fin m) ℤ,
      u'.v.ν (aeval (fun i => (x (r i) : ℂ)) h) < 1 ↔ (p : b.R) ∣ aeval r h := fun u' x i h => by
    rw [← show ((x (aeval r h) : u'.W) : ℂ) = aeval (fun i => (x (r i) : ℂ)) h from aevalIdentity_86 (u'.W.subtype.comp x) r h, ← w1Impl]
    exact ⟨i _, fun d => by simpa only [map_natCast] using map_dvd x d⟩
  obtain ⟨τ, iso, c⟩ := uSInProof p u e lamSubmodule u₁ s₂ s₁ (Fin m) (fun i => x₂ (r i)) (fun i => x₁ (r i)) g₂ g₁
    (fun i => ⟨((lamSubmodule.hW _).1 (x₂ _).2).2, ((u₁.hW _).1 (x₁ _).2).2⟩) fun h => (key lamSubmodule x₂ i₂ h).trans (key u₁ x₁ i₁ h).symm
  let x := (restrictSubsemiringDep iso).toRingHom.comp x₂
  have cg : idealSpan_2 p x = idealSpan_2 p x₁ := ht _ _ _ fun i => by
    rw [← hr i]
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((w1Impl u₁ (x := x (r i) - x₁ (r i))).2 (c i)))
  have measurableGtMvPolynomial := PadicPlaces.A.subEqZeroEqZeroEq lamSubmodule u₁ τ.toRingHom iso.1
  have := X.valuationStrictBound iso ((congrArg τ (a₂ _ X.al)).symm.trans ((measurableGtMvPolynomial _).trans (a₁ _ X.al))) (fun _ => rfl) v
    ((hq x (fun f => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun cg (idealSpan_3 p _ f)))) _).2 rfl)
  exact τ.injective (this.symm.trans (measurableGtMvPolynomial q).symm)

end PureShimura.PadicPlaces.idealMvPolynomial_6
