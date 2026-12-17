import P.SpecialClosureComplexity.HilbertFunctionBounds.Isomorphic
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.FactorizationGeneralLinearGroup

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.SpecialClosureComplexity PureShimura.E PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.Top.U Module PureShimura.AdelicGaloisAction IsUltrametricDist
open PureShimura.E.IsRegularIsAdicCompleteCondition hiding algebraMapIdentity_2 mapMatrixIdentity
open scoped PureShimura.E.IsRegularIsAdicCompleteCondition
open W (PrimeMatrixCondition aevalIff_2 IsStarProjectionCondition)
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
variable {l : ℕ} [Fact l.Prime] {n m : ℕ} {L : LieLattice n} {𝔥 : adjoinFiniteDimensional n ℚ_[l]} {g g' ε : FlipCondition n ℚ_[l]} {r : ℝ}
abbrev IsHomogeneousAevalCondition (n l : ℕ) [Fact l.Prime] := GL (Fin n) ℚ_[l]
theorem normedFieldEqNorm (h : ‖g‖ ≤ r) (a : MatrixMvPolynomialCondition n ℚ_[l]) : ‖g *ᵥ a‖ ≤ r * ‖a‖ :=
  have tendstoGtAtTop := (norm_nonneg g).trans h
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => show ‖∑ k, g i k * a k‖ ≤ _ from
    norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul ((normLeHouse tendstoGtAtTop).1 h i k) (norm_le_pi_norm a k) (norm_nonneg _) tendstoGtAtTop)
theorem matrixZMod : (l : ℝ) ^ (-m : ℤ) = ‖(l : ℚ_[l])‖ ^ m := by rw [Padic.norm_p, _root_.zpow_neg, zpow_natCast, inv_pow]
theorem normLeOneInProof_10 : ‖(l : ℚ_[l])‖ ^ m ≤ 1 := pow_le_one₀ tendstoGtAtTop.le residueIffSub.le
theorem triImpl {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b c : E} (h : ‖a - b‖ ≤ r) (h' : ‖b - c‖ ≤ r) : ‖a - c‖ ≤ r :=
  sub_add_sub_cancel a b c ▸ (norm_add_le_max _ _).trans (max_le h h')
theorem matrixInProof_472 (h : ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) : matrixInProof_40 𝔥 m g := fun a u _ => ⟨_, h a u, by rw [sub_self, norm_zero]; positivity⟩
theorem matrixInProof_619 (h : matrixInProof_40 𝔥 m g) (d : ‖g' - g‖ ≤ ‖(l : ℚ_[l])‖ ^ m) : matrixInProof_40 𝔥 m g' := fun a u v => (h a u v).imp fun _ q => ⟨q.1, triImpl (by
  rw [← sub_mulVec, matrixZMod]; exact (normedFieldEqNorm d a).trans (mul_le_of_le_one_right (by positivity) v)) q.2⟩
theorem matrixInProof_675 (b : ‖g‖ ≤ 1) (b' : ‖g'‖ ≤ 1) (h : matrixInProof_40 𝔥 m g) (h' : matrixInProof_40 𝔥 m g') : matrixInProof_40 𝔥 m (g * g') := fun a u v => by
  obtain ⟨c, c1, c2⟩ := h' a u v
  have c3Impl : ‖c - 0‖ ≤ 1 := triImpl (b := g' *ᵥ a) ((norm_sub_rev _ _).trans_le (c2.trans (matrixZMod.trans_le normLeOneInProof_10)))
    (by rw [sub_zero]; exact (normedFieldEqNorm b' a).trans (by rwa [one_mul]))
  obtain ⟨d, d1, d2⟩ := h c c1 (by rwa [sub_zero] at c3Impl)
  refine ⟨d, d1, triImpl ?_ d2⟩
  rw [← mulVec_mulVec, ← mulVec_sub]
  exact (normedFieldEqNorm b _).trans (by rwa [one_mul])
theorem normLeOneInProof_6 (a : ‖g‖ ≤ 1) (b : ‖g'‖ ≤ 1) : ‖g * g'‖ ≤ 1 := (nlImpl a _).trans b
variable (L l) in
def intermediateFieldInProof_13 : Subgroup (IsHomogeneousAevalCondition n l) where
  carrier := {g | MvPolynomialIsHomogeneousCondition L g.1 ∧ ‖g.1‖ ≤ 1 ∧ ‖g⁻¹.1‖ ≤ 1}
  mul_mem' a b := ⟨a.1.mul b.1, normLeOneInProof_6 a.2.1 b.2.1, normLeOneInProof_6 b.2.2 a.2.2⟩
  one_mem' := ⟨(submonoidInProof_14 L).one_mem.2, matrixEqN, matrixEqN⟩
  inv_mem' {g} a := ⟨a.1.fderivIdentity g.mul_inv, a.2.2, a.2.1⟩
theorem matrixInProof_861 {u : IsHomogeneousAevalCondition n l} (k : u ∈ intermediateFieldInProof_13 l L) (h : matrixInProof_40 𝔥 m u.1) : matrixInProof_40 𝔥 m u⁻¹.1 := by
  obtain ⟨j, j0Impl, d⟩ := finrankEqSubmodule (G := (intermediateFieldInProof_13 l L).toSubmonoid.map (Units.coeHom _)) (fun _ ⟨v, w, e⟩ => e ▸ ⟨w.2.1, _, ⟨_, (intermediateFieldInProof_13 l L).inv_mem w, rfl⟩,
    v.mul_inv, v.inv_mul⟩) ⟨u, k, rfl⟩ (pow_pos (tendstoGtAtTop (l := l)) m)
  have p : ∀ i, matrixInProof_40 𝔥 m (u ^ i).1 := fun i => by
    induction i with
    | zero => exact matrixInProof_472 fun a v => by rwa [pow_zero, Units.val_one, one_mulVec]
    | succ i ih => exact pow_succ u i ▸ matrixInProof_675 (pow_mem k i).2.1 k.2.1 ih h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt j0Impl
  refine matrixInProof_619 (p i) ?_
  rw [norm_sub_rev, show (u ^ i).1 - u⁻¹.1 = (u.1 ^ (0 + i + 1) - 1) * u⁻¹.1 by
    rw [sub_mul, one_mul, pow_succ, mul_assoc, u.mul_inv, mul_one, zero_add, Units.val_pow_eq_pow_val]]
  exact (finrankEqProd k.2.2 _).trans d.le
variable (L 𝔥 m) in
def StabilizerModPrimePow : Subgroup (IsHomogeneousAevalCondition n l) where
  carrier := {g | g ∈ intermediateFieldInProof_13 l L ∧ matrixInProof_40 𝔥 m g.1}
  mul_mem' a b := ⟨mul_mem a.1 b.1, matrixInProof_675 a.1.2.1 b.1.2.1 a.2 b.2⟩
  one_mem' := ⟨one_mem _, matrixInProof_472 fun a v => by rwa [Units.val_one, one_mulVec]⟩
  inv_mem' a := ⟨inv_mem a.1, matrixInProof_861 a.1 a.2⟩
theorem mulMemSubmoduleSystem {a b : IsHomogeneousAevalCondition n l} (p : a ∈ intermediateFieldInProof_13 l L) (q : b ∈ intermediateFieldInProof_13 l L) (d : ‖b.1 - a.1‖ ≤ ‖(l : ℚ_[l])‖ ^ m) : a⁻¹ * b ∈ StabilizerModPrimePow m L 𝔥 :=
  ⟨mul_mem (inv_mem p) q, matrixInProof_619 (StabilizerModPrimePow m L 𝔥).one_mem.2 (by
    rw [← inv_mul_cancel a, Units.val_mul, Units.val_mul, ← mul_sub]; exact (nlImpl p.2.2 _).trans d)⟩
theorem intermediateFieldIffAdjugateMatrix {u : IsHomogeneousAevalCondition n l} : u ∈ intermediateFieldInProof_13 l L ↔ adjugateMatrix L u.1 := by
  rw [adjugateMatrix, ← coe_units_inv, ExistsSubsetImageFiniteAndNonsingTheory.normIff_8 one_pos.le, ExistsSubsetImageFiniteAndNonsingTheory.normIff_8 one_pos.le]
  exact and_congr_left' ⟨fun h => ⟨u.isUnit, h⟩, And.right⟩
theorem gIdentity_16 (h : adjugateMatrix L g) : ∃ u ∈ intermediateFieldInProof_13 l L, u.1 = g := ⟨h.1.1.unit, intermediateFieldIffAdjugateMatrix.2 h, rfl⟩
variable (L l) in
def subgroupInProof_24 : Subgroup (IsHomogeneousAevalCondition n l) where
  carrier := {g | MvPolynomialIsHomogeneousCondition L g.1 ∧ g.1 ∈ isHomogeneousMemAlgebraMap L ℚ_[l]}
  mul_mem' a b := ⟨a.1.mul b.1, mul_mem a.2 b.2⟩
  one_mem' := ⟨(submonoidInProof_14 L).one_mem.2, one_mem _⟩
  inv_mem' {g} a := ⟨a.1.fderivIdentity g.mul_inv, addSubgroupMembership_8 a.2 g.mul_inv⟩
def IsAlgebraicSubringCondition_2 (c : ε ∈ prodGt L ℚ_[l]) (i : ε * ε = ε) : subgroupInProof_24 l L →* IsHomogeneousAevalCondition n l :=
  MonoidHom.toHomUnits ⟨⟨fun g => epImpl ε g.1.1, oneIdentity_100⟩, fun a _ => mulIdentity_376 i (coefficientNormIffAddSubgroup.1 a.2.2 ε c)⟩
section
variable {c : ε ∈ prodGt L ℚ_[l]} {i : ε * ε = ε} {u : subgroupInProof_24 l L}
theorem intermediateFieldMembership_7 (b : ‖ε‖ ≤ 1) (p : ‖ε * u.1.1‖ ≤ 1) (q : ‖ε * u.1⁻¹.1‖ ≤ 1) : IsAlgebraicSubringCondition_2 c i u ∈ intermediateFieldInProof_13 l L :=
  have e : ‖1 - ε‖ ≤ 1 := triImpl (b := 0) (by rw [sub_zero]; exact matrixEqN) (by rwa [zero_sub, norm_neg])
  ⟨mulAssocAddMulVec c i u.2.1, (norm_add_le_max _ _).trans (max_le p e), (norm_add_le_max _ _).trans (max_le q e)⟩
theorem matrixIff_32 (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) : matrixInProof_40 𝔥 m (IsAlgebraicSubringCondition_2 c i u).1 ↔ matrixInProof_40 𝔥 m u.1.1 := forall₂_congr fun a v => by
  rw [show (IsAlgebraicSubringCondition_2 c i u).1 *ᵥ a = u.1.1 *ᵥ a by
    rw [← h a v, mulVec_mulVec, mulVec_mulVec, coefficientNormIffAddSubgroup.1 u.2.2 ε c]
    exact congrArg (· *ᵥ a) (mulIdentity_470 i (coefficientNormIffAddSubgroup.1 u.2.2 ε c))]
end
omit [Fact l.Prime] in
theorem derivationInProof_15 {N N' : ℕ} {α β : FlipCondition n ℚ} (a : MvPolynomialIsHomogeneousCondition_2 N α) (b : MvPolynomialIsHomogeneousCondition_2 N' β) : MvPolynomialIsHomogeneousCondition_2 (N * N') (α * β) := by
  obtain ⟨a1, a2, A, A', a3, a4Impl⟩ := a
  obtain ⟨b1Impl, b2Impl, B, B', b3Impl, b4Impl⟩ := b
  refine ⟨Nat.mul_pos a1 b1Impl, det_mul α β ▸ mul_ne_zero a2 b2Impl, A * B, B' * A', (map_mul (adjoinEqA ℚ) _ _).trans ?_, (map_mul (adjoinEqA ℚ) _ _).trans ?_⟩
  · rw [show adjoinEqA ℚ A = _ from a3, show adjoinEqA ℚ B = _ from b3Impl, smul_mul_smul_comm, Nat.cast_mul]
  · rw [show adjoinEqA ℚ B' = _ from b4Impl, show adjoinEqA ℚ A' = _ from a4Impl, smul_mul_smul_comm, Nat.cast_mul, mul_comm, Matrix.mul_inv_rev]
omit [Fact l.Prime] in
theorem onePosIsUnitIffIsUnitDet (γ : memPts n) : MvPolynomialIsHomogeneousCondition_2 1 (AdicIndexBounds.existsIsUnitFactorial γ).1 := ⟨one_pos, ((isUnit_iff_isUnit_det _).1 (AdicIndexBounds.existsIsUnitFactorial γ).isUnit).ne_zero, γ.1, γ⁻¹.1,
  by rw [Nat.cast_one, one_smul]; rfl, by rw [Nat.cast_one, one_smul, ← coe_units_inv]; rfl⟩
omit [Fact l.Prime] in
theorem submoduleZModEqAlg {A B : Type} [Inhabited A] {S : Set A} {s : Finset B} {R : A → B → Prop} (h : ∀ a ∈ S, ∃ t ∈ s, R a t) :
    ∃ s' : Finset A, s'.card ≤ s.card ∧ ∀ a ∈ S, ∃ a' ∈ s', a' ∈ S ∧ ∃ t, R a t ∧ R a' t := by
  classical
  choose! f q using fun t (u : ∃ a, a ∈ S ∧ R a t) => u
  exact ⟨s.image f, Finset.card_image_le, fun a u => let ⟨t, v, w⟩ := h a u
    ⟨f t, Finset.mem_image_of_mem f v, (q t ⟨a, u, w⟩).1, t, w, (q t ⟨a, u, w⟩).2⟩⟩

variable {D : Dt} {𝔥 : adjoinFiniteDimensional D.n ℚ_[l]} {γ : memPts D.n} {ε T : FlipCondition D.n ℚ_[l]}
abbrev memPts_2 (l : ℕ) [Fact l.Prime] : memPts n →* IsHomogeneousAevalCondition n l := (AdicIndexBounds.existsCastSubmatrix l).comp AdicIndexBounds.existsIsUnitFactorial
theorem memPtsIdentity (γ : memPts n) : (memPts_2 l γ).1 = isHomogeneousDvdCastRingHom l γ.1 := mvPolynomialCast _
variable (m 𝔥) in
def singleIdentityLeD : Subgroup (memPts D.n) := D.subMembership 3 ⊓ (StabilizerModPrimePow m D.L 𝔥).comap (memPts_2 l)
theorem memPtsMemIntermediateField {M : ℕ} (h : γ ∈ D.subMembership M) : memPts_2 l γ ∈ intermediateFieldInProof_13 l D.L :=
  ⟨memPtsIdentity (l := l) γ ▸ idealIdentityIdentity_3 (((canonicalHeights D M).1 γ).1 h).1, memPtsIdentity (l := l) γ ▸ nz _, by rw [← map_inv, memPtsIdentity]; exact nz _⟩
theorem matrixSubmoduleSystemMem (h : γ ∈ D.subMembership 3) (c : expSym (l ^ m) γ.1 1) : γ ∈ singleIdentityLeD m 𝔥 := ⟨h, memPtsMemIntermediateField h, matrixInProof_619 (StabilizerModPrimePow m D.L 𝔥).one_mem.2 (by
  rw [memPtsIdentity, Units.val_one, ← oneIdentity_30]; exact (normLeHouse (by positivity)).2 (expSymIffNorm.1 c))⟩
theorem mulPosDvd_5 {j : ℕ} (h : m ≤ j) : MatrixZModCondition D (singleIdentityLeD m 𝔥) (15 * l ^ j) := ⟨Nat.mul_pos (by decide) (mvPolynomialPolynomial j), Dvd.dvd.mul_right (by decide) _,
  fun γ u => matrixSubmoduleSystemMem (IsRegularIsAdicCompleteCondition.subMembershipLePow (Dvd.dvd.mul_right (by decide) _) u) (expSym_4 ((pow_dvd_pow l h).mul_left 15) (((canonicalHeights D _).1 γ).1 u).2),
  inf_le_left⟩
variable (l) in
theorem comapDistinct (valuationLePow : GaloisActionOnPoints.ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.AnalyticOnNhdMetricCondition) (notBallCountable : SubfieldExplicitInequalities D) : ∃ r > 0, ∀ (𝔥 : adjoinFiniteDimensional D.n ℚ_[l]) (m : ℕ) (s : Finset (FlipCondition D.n ℚ_[l])),
    (∀ g ∈ s, adjugateMatrix D.L g ∧ subringInProof_13 r g 1 ∧ ∀ g' ∈ s, matrixInProof_40 𝔥 m (g⁻¹ * g') → g = g') → s.card ≤ (singleIdentityLeD m 𝔥).relIndex (D.subMembership 3) := by
  obtain ⟨r, submoduleSubsetSpan, H⟩ := ContinuousOnPiNormIntLeOneTheory.idealMembership_2 D l (D.subMembership 3) le_rfl (submoduleMembership_51 valuationLePow notBallCountable three_pos dvd_rfl)
  refine ⟨r, submoduleSubsetSpan, fun 𝔥 m s h => ?_⟩
  have p := pow_pos (tendstoGtAtTop (l := l)) m
  choose f f1 f2 using fun g : s => H g (h g g.2).1.1 (h g g.2).2.1 _ p
  choose u u1 primrecGtUnpair using fun g : s => gIdentity_16 (h g g.2).1
  haveI : NeZero (l ^ m) := ⟨(mvPolynomialPolynomial m).ne'⟩
  haveI : ((singleIdentityLeD m 𝔥).subgroupOf (D.subMembership 3)).FiniteIndex := Subgroup.finiteIndex_of_le
    (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod (l ^ m)))).comp (D.subMembership 3).subtype).ker) fun γ q =>
      matrixSubmoduleSystemMem γ.2 (expSymIffCastRingHom.2 ((congrArg Units.val q).trans (Matrix.map_one _ (map_zero _) (map_one _)).symm))
  have q : ∀ g, (u g)⁻¹ * memPts_2 l (f g) ∈ StabilizerModPrimePow m D.L 𝔥 := fun g => mulMemSubmoduleSystem (u1 g) (memPtsMemIntermediateField (f1 g)) (primrecGtUnpair g ▸ ((normIff_3 p).2 (f2 g)).le)
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun g => (QuotientGroup.mk ⟨f g, f1 g⟩ : D.subMembership 3 ⧸ (singleIdentityLeD m 𝔥).subgroupOf _)) fun g g' e =>
    Subtype.ext ((h g g.2).2.2 g' g'.2 ?_)
  have := mul_mem (mul_mem (q g) (show memPts_2 l ((f g)⁻¹ * f g') ∈ _ from (QuotientGroup.eq.1 e).2)) (inv_mem (q g'))
  rw [map_mul, map_inv, show (u g)⁻¹ * memPts_2 l (f g) * ((memPts_2 l (f g))⁻¹ * memPts_2 l (f g')) * ((u g')⁻¹ * memPts_2 l (f g'))⁻¹ = (u g)⁻¹ * u g' by
    group] at this
  rw [← primrecGtUnpair, ← primrecGtUnpair, ← coe_units_inv]
  exact this.2
omit [Fact l.Prime] in
theorem qParamIff {g : AdicIndexBounds.subalgebraInProof_2 D.n} (a : D.Hom D g.1) (b : g.1 ∈ isHomogeneousMemAlgebraMap D.L ℚ) : g ∈ AdicIndexBounds.Q D :=
  ⟨⟨⟨a.1, MvPolynomialIsHomogeneousCondition.fderivIdentity a.1 g.mul_inv⟩, fun X c => (mulIff_10.1 b X c).symm, fun X c => (mulIff_10.1 (addSubgroupMembership_8 b g.mul_inv) X c).symm⟩,
    Subgroup.subset_closure a⟩
omit [Fact l.Prime] in
theorem primeTwoLeRflMem (ul : PrimeCoprimeCondition) (h : γ ∈ D.subMembership 3) : SubgroupZModCondition.isAlgebraicIff γ.1 ∈ isHomogeneousMemAlgebraMap D.L ℚ :=
  mulIff_10.2 (ul D 2 3 Nat.prime_two le_rfl (by decide) _ (subfieldMembership two_pos h))
theorem subgroupMembership_3 {g : AdicIndexBounds.subalgebraInProof_2 D.n} (h : g ∈ AdicIndexBounds.Q D) : AdicIndexBounds.existsCastSubmatrix l g ∈ subgroupInProof_24 l D.L :=
  have a : MvPolynomialIsHomogeneousCondition D.L g.1 := h.1.1.1
  have b : g.1 ∈ isHomogeneousMemAlgebraMap D.L ℚ := mulIff_10.2 fun X c => (h.1.2.1 X c).symm
  show MvPolynomialIsHomogeneousCondition D.L (mvPolynomialInProof_5 ℚ_[l] g.1) ∧ mvPolynomialInProof_5 ℚ_[l] g.1 ∈ isHomogeneousMemAlgebraMap D.L ℚ_[l] from ⟨mapMatrixInProof_3 (Rat.castHom ℚ_[l]) a, mvPolynomialMembership_21 b⟩
omit [Fact l.Prime] in
theorem submoduleSubmodule_6 {Γ Ξ hyInProof_2 d} (h : SubmoduleSubmoduleCondition D Γ hyInProof_2 d) (e : Ξ ⊆ hyInProof_2) : SubmoduleSubmoduleCondition D Γ Ξ d :=
  let ⟨k, U, x, d, p, q, H⟩ := h
  ⟨k, U, x, d, p, q, fun y u => H y (e u)⟩
variable (T 𝔥 m) in
def DDImpl (c : ε ∈ prodGt D.L ℚ_[l]) (i : ε * ε = ε) (N : ℕ) : Set (AdicIndexBounds.subalgebraInProof_2 D.n) := {δ | δ ∈ AdicIndexBounds.Q D ∧ δ ≠ 1 ∧ MvPolynomialIsHomogeneousCondition_2 N δ.1 ∧
  ∃ κ : subgroupInProof_24 l D.L, (AdicIndexBounds.existsCastSubmatrix l δ * κ.1).1 = κ.1.1 * T ∧ IsAlgebraicSubringCondition_2 c i κ ∈ StabilizerModPrimePow m D.L 𝔥}
set_option maxHeartbeats 800000 in
theorem existsAdjugateMatrixMatrix (differentiableOnIdentity : AdicIndexBounds.SubalgebraSubMembershipCondition) (ul : PrimeCoprimeCondition) {w r Δ : ℕ} {z : _ → Fin r → ℂ} (em : W.RankMatrixCondition D 3 w z Δ) (N : ℕ) (c : ε ∈ prodGt D.L ℚ_[l])
    (i : ε * ε = ε) (b : ‖ε‖ ≤ 1) (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) (t : T * ε = ε * T) : ∃ C, ∀ (m : ℕ) (s : Finset (FlipCondition D.n ℚ_[l])) Ξ,
    (∀ g, adjugateMatrix D.L g → g * T = T * g → ∃ g' ∈ s, adjugateMatrix D.L g' ∧ matrixInProof_40 𝔥 m (g'⁻¹ * g)) →
    (∀ y ∈ Ξ, y ∈ D.X ∧ ∃ δ ∈ DDImpl m 𝔥 T c i N, aevalIff_2 δ.1 y = y) → SubmoduleSubmoduleCondition D (singleIdentityLeD m 𝔥) Ξ (s.card * C) := by
  obtain ⟨c₀, differentiableOnIdentity⟩ := differentiableOnIdentity D.n
  refine ⟨(Δ + N + 2) ^ c₀, fun m s Ξ hs powerSeriesCoeff_13 => ?_⟩
  have lq : ∀ g ∈ (D.subMembership 3).map AdicIndexBounds.existsIsUnitFactorial, g ∈ AdicIndexBounds.Q D ∧ MvPolynomialIsHomogeneousCondition_2 1 g.1 ∧ AdicIndexBounds.existsCastSubmatrix l g ∈ intermediateFieldInProof_13 l D.L := by
    rintro _ ⟨γ, u, rfl⟩
    exact ⟨qParamIff (subfieldMembership two_pos u).1 (primeTwoLeRflMem ul u), onePosIsUnitIffIsUnitDet γ, memPtsMemIntermediateField u⟩
  have algebraMapIdentity_6 : ∀ u : subgroupInProof_24 l D.L, u.1 ∈ intermediateFieldInProof_13 l D.L → IsAlgebraicSubringCondition_2 c i u ∈ intermediateFieldInProof_13 l D.L := fun u k => intermediateFieldMembership_7 b (normLeOneInProof_6 b k.2.1) (normLeOneInProof_6 b k.2.2)
  refine submoduleSubmodule_6 (differentiableOnIdentity D w r z Δ N _ s.card (singleIdentityLeD m 𝔥)
    (fun δ => {g | δ.2 = δ.1 ∧ g ∈ (D.subMembership 3).map AdicIndexBounds.existsIsUnitFactorial ∧ g⁻¹ * δ.1 * g ∈ DDImpl m 𝔥 T c i N}) le_rfl em (mulPosDvd_5 le_rfl) fun δ => ⟨?_, ?_⟩)
    fun y u => ?_
  rotate_right
  · obtain ⟨v, δ, a, e⟩ := powerSeriesCoeff_13 y u
    exact ⟨(δ, δ), 1, ⟨rfl, one_mem _, by simpa using a⟩, y, v, e, e, ((congrArg (· *ᵥ y) matrixEqOne).trans (one_mulVec y)).symm⟩
  · rintro g ⟨e, u, a⟩
    have e' : δ.1 = g * (g⁻¹ * δ.1 * g) * g⁻¹ := by group
    have o : δ.1 ∈ AdicIndexBounds.Q D ∧ MvPolynomialIsHomogeneousCondition_2 N δ.1.1 := e' ▸ ⟨mul_mem (mul_mem (lq g u).1 a.1) (inv_mem (lq g u).1), by
      simpa only [one_mul, mul_one, Units.val_mul] using derivationInProof_15 (derivationInProof_15 (lq g u).2.1 a.2.2.1) (lq _ (inv_mem u)).2.1⟩
    refine ⟨(lq g u).1, fun z => a.2.1 (by simp [z]), by simpa [e] using o, fun γ v => ⟨by rw [e], mul_mem v u, ?_⟩⟩
    rwa [show (γ * g)⁻¹ * (γ * δ.1 * γ⁻¹) * (γ * g) = g⁻¹ * δ.1 * g by group]
  · have e : ∀ g, g ∈ (D.subMembership 3).map AdicIndexBounds.existsIsUnitFactorial → g⁻¹ * δ.1 * g ∈ DDImpl m 𝔥 T c i N → ∃ κ g' : subgroupInProof_24 l D.L, g'.1 = AdicIndexBounds.existsCastSubmatrix l g ∧
        IsAlgebraicSubringCondition_2 c i κ ∈ StabilizerModPrimePow m D.L 𝔥 ∧ (AdicIndexBounds.existsCastSubmatrix l δ.1).1 * (g' * κ).1.1 = (g' * κ).1.1 * T := fun g u ⟨_, _, _, κ, a, a'⟩ =>
      ⟨κ, ⟨_, subgroupMembership_3 (lq g u).1⟩, rfl, a', show _ * (AdicIndexBounds.existsCastSubmatrix l g * κ.1).1 = (AdicIndexBounds.existsCastSubmatrix l g * κ.1).1 * T by
        rw [Units.val_mul _ κ.1, mul_assoc, ← a, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, map_mul, map_mul, map_inv]
        exact congrArg _ (by group)⟩
    by_cases z : ∃ g, g ∈ (D.subMembership 3).map AdicIndexBounds.existsIsUnitFactorial ∧ g⁻¹ * δ.1 * g ∈ DDImpl m 𝔥 T c i N
    swap
    · exact ⟨∅, Nat.zero_le _, fun g u => (z ⟨g, u.2⟩).elim⟩
    obtain ⟨g₀, u₀, a₀⟩ := z
    obtain ⟨infinitePlaceInProof, g₁, e₀, p₀, q₀⟩ := e g₀ u₀ a₀
    have k₀ : IsAlgebraicSubringCondition_2 c i (g₁ * infinitePlaceInProof) ∈ intermediateFieldInProof_13 l D.L := map_mul (IsAlgebraicSubringCondition_2 c i) _ _ ▸ mul_mem (algebraMapIdentity_6 _ (e₀ ▸ (lq _ u₀).2.2)) p₀.1
    generalize g₁ * infinitePlaceInProof = v at q₀ k₀
    obtain ⟨s', s1, s2⟩ := submoduleZModEqAlg (s := s) (S := {g | g ∈ (D.subMembership 3).map AdicIndexBounds.existsIsUnitFactorial ∧ g⁻¹ * δ.1 * g ∈ DDImpl m 𝔥 T c i N}) (R := fun g t =>
      ∃ (g' : subgroupInProof_24 l D.L) (u : IsHomogeneousAevalCondition D.n l), g'.1 = AdicIndexBounds.existsCastSubmatrix l g ∧ u.1 = t ∧ u⁻¹ * ((IsAlgebraicSubringCondition_2 c i v)⁻¹ * IsAlgebraicSubringCondition_2 c i g') ∈ StabilizerModPrimePow m D.L 𝔥) fun g u => by
        obtain ⟨κ, g', e1, p, q⟩ := e g u.1 u.2
        have k : IsAlgebraicSubringCondition_2 c i (v⁻¹ * (g' * κ)) ∈ intermediateFieldInProof_13 l D.L := by
          rw [map_mul, map_mul, map_inv]
          exact mul_mem (inv_mem k₀) (mul_mem (algebraMapIdentity_6 _ (e1 ▸ (lq _ u.1).2.2)) p.1)
        have cm : Commute (v.1⁻¹.1 * (g' * κ).1.1) T := by
          rw [commute_iff_eq, mul_assoc, ← q, ← mul_assoc, ← mul_assoc, (Units.inv_mul_eq_iff_eq_mul _).2 (((Units.eq_mul_inv_iff_mul_eq _).2
            q₀).trans (mul_assoc _ _ _))]
        obtain ⟨t', t1, t2, t3Impl⟩ := hs _ (intermediateFieldIffAdjugateMatrix.1 k) (((Commute.symm t).mul_left cm).add_left ((Commute.one_left T).sub_left (Commute.symm t)))
        obtain ⟨u', u1, rfl⟩ := gIdentity_16 t2
        have := mul_mem (show u'⁻¹ * _ ∈ StabilizerModPrimePow m D.L 𝔥 from ⟨mul_mem (inv_mem u1) k, by rwa [← coe_units_inv] at t3Impl⟩) (inv_mem p)
        rw [map_mul, map_mul, map_inv, mul_assoc, mul_assoc, mul_inv_cancel_right] at this
        exact ⟨_, t1, g', u', e1, rfl, this⟩
    refine ⟨s', s1, fun g u => ?_⟩
    obtain ⟨a, a1, a2, _, ⟨g', u', e1, rfl, p⟩, g'', u'', e2, e3Impl, p'⟩ := s2 g u.2
    obtain ⟨γ, w, e4⟩ := mul_mem (inv_mem a2.1) u.2.1
    have := mul_mem (inv_mem p') p
    rw [Units.ext e3Impl, show (u'⁻¹ * ((IsAlgebraicSubringCondition_2 c i v)⁻¹ * IsAlgebraicSubringCondition_2 c i g''))⁻¹ * (u'⁻¹ * ((IsAlgebraicSubringCondition_2 c i v)⁻¹ * IsAlgebraicSubringCondition_2 c i g')) = (IsAlgebraicSubringCondition_2 c i g'')⁻¹ * IsAlgebraicSubringCondition_2 c i g' by
      group, ← map_inv, ← map_mul] at this
    refine ⟨a, a1, γ, ⟨w, memPtsMemIntermediateField w, ?_⟩, e4⟩
    rw [MonoidHom.comp_apply, e4, map_mul, map_inv, ← e1, ← e2]
    have r := (matrixIff_32 h).1 this.2
    rwa [Subgroup.coe_mul, Subgroup.coe_inv] at r
end PureShimura.E7
