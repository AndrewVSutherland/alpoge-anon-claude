import P.SiegelModularVarieties.ProductLieSubalgebras.MsHT
import P.SiegelModularVarieties.ProductLieSubalgebras.ToSubmoduleLam
import P.SiegelModularVarieties.AnalyticDiscs.MatrixEqArithmeticAction
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv FamImpl kroneckerMapCast_2 kroneckerMapCast spanInsert submoduleInProof_67 Dd mulAutConj valuationStrictBound ArithmeticSubmoduleMatrixCondition SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem subSubmodule (F : frameInProof) : ExpLieCondition.SubmoduleSubmoduleLieCondition_2 := fun _ _ _ h =>
  have u : IsSymmSubCondition (⊥ : Sub _) := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
  ⟨F.lieIffLie h u, F.submoduleSubmoduleInclusion_3 h u, fun _ => F.aMembership_17 h u, fun _ => F.derivationArithmeticAction h⟩
theorem subInProof_68 : IsSymmSubCondition (⊥ : Sub r) := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
theorem botBound (𝔩 : Lie (g + r)) : detNeAlgebraMap g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, hS, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 hS]; simp)
theorem mulIdentity_51 {G : ℕ} {α β : submoduleAddSubmonoid G} {a b c : Lie G} (h : SiegelModularVarieties.numberFieldHeight (derivationInProof α.1) b c) (k : SiegelModularVarieties.numberFieldHeight (derivationInProof β.1) a b) :
    SiegelModularVarieties.numberFieldHeight (derivationInProof (α * β).1) a c := factorialMat fun A => by rw [mulIdentity_111, iffDerivationCastMatrix k, iffDerivationCastMatrix h]
theorem starEqAeval {G : ℕ} {α : submoduleAddSubmonoid G} {a b : Lie G} (h : SiegelModularVarieties.numberFieldHeight (derivationInProof α.1) a b) : SiegelModularVarieties.numberFieldHeight (derivationInProof (α⁻¹).1) b a :=
  factorialMat fun A => by rw [iffDerivationCastMatrix h, xIdentity_20]
theorem mulIdentity_420 {R : Type} [CommRing R] (A B : Bool → matrixSymplecticGroup (g + r) R) : mvPolynomialIdentity_20 A * mvPolynomialIdentity_20 B = mvPolynomialIdentity_20 fun j => A j * B j :=
  yEqZ fun s t => by rw [mulIdentity_202, mulIdentitySubmatrixApplyEq, mulIdentitySubmatrixApplyEq]; split_ifs <;> simp
theorem addEqOne_5 {R : Type} [CommRing R] : mvPolynomialIdentity_20 (fun _ => (1 : matrixSymplecticGroup (g + r) R)) = 1 := yEqZ fun s t => by
  have := mulIdentity_202 (R := R) (g := g) (r := r) s t (fun _ => 1) 1
  rwa [mul_one, one_mul] at this
abbrev powIdentity_2 (T : Bool → Pt (g + r)) : Pt ((g + g) + (r + r)) := boundedDegreeMembership (T false) (T true)
theorem piFiniteIccLe_2 (G Y : ℕ) : {B : matrixSymplecticGroup G ℤ | ∀ i j, |B i j| ≤ Y}.Finite :=
  (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-(Y : ℤ)) Y).subset fun _ h i j => abs_le.1 (h i j)
theorem lieToSubmodule_3 (G Y : ℕ) : {𝔮 : Lie G | SubmoduleSpanCondition 𝔮.toSubmodule Y}.Finite := by
  have le : ∀ a b : Lie G, SubmoduleSpanCondition a.toSubmodule Y → {B : matrixSymplecticGroup G ℤ | (∀ i j, |B i j| ≤ Y) ∧ derivationInProof B ∈ a} =
      {B : matrixSymplecticGroup G ℤ | (∀ i j, |B i j| ≤ Y) ∧ derivationInProof B ∈ b} → a ≤ b := fun a b h e x hx =>
    (Submodule.span_le (p := b.toSubmodule)).2 (by rintro _ ⟨h1, B, h2, rfl⟩; exact (e.subset ⟨h2, h1⟩).2) (h hx)
  exact Set.Finite.of_injOn (f := fun 𝔮 : Lie G => {B : matrixSymplecticGroup G ℤ | (∀ i j, |B i j| ≤ Y) ∧ derivationInProof B ∈ 𝔮})
    (t := {s | s ⊆ {B : matrixSymplecticGroup G ℤ | ∀ i j, |B i j| ≤ Y}}) (fun _ _ _ h => h.1) (fun a ha b hb e => le_antisymm (le a b ha e) (le b a hb e.symm)) (piFiniteIccLe_2 G Y).finite_subsets
theorem preimageSubtype (G Y : ℕ) : {κ : submoduleAddSubmonoid G | Bd Y κ.1}.Finite :=
  ((piFiniteIccLe_2 G Y).preimage Subtype.val_injective.injOn).subset fun κ h i j => by
    have := h i j
    rw [Int.norm_eq_abs] at this
    exact_mod_cast this
theorem rangePolynomialIdentityLe {𝔩 : Lie (g + r)} {N N' : ℕ} (h : TotalDegreeCondition 𝔩 N) (hN : N ≤ N') : TotalDegreeCondition 𝔩 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (by exact_mod_cast hN), z⟩)⟩

namespace frameInProof
variable (F : frameInProof)
include F
theorem coeffMembershipIdentity_12 {γ : submoduleAddSubmonoid (g + r)} (k : baseVarInProof γ) : ∃ γ₀ : submoduleAddSubmonoid g, γ₀.1 = coeffMembership γ.1 :=
  let ⟨a, _, _, h, _⟩ := ((F.prodEqMul g r).2.2.1 γ k).2
  ⟨a, h⟩
theorem coeffMembershipIdentity_17 {γ : submoduleAddSubmonoid (g + r)} (k : baseVarInProof γ) {γ₀ : submoduleAddSubmonoid g} (e : γ₀.1 = coeffMembership γ.1) : (γ₀⁻¹).1 = coeffMembership (γ⁻¹).1 := by
  obtain ⟨δ, h⟩ := F.coeffMembershipIdentity_12 (baseVarInProof_3 k)
  have := coeffMembership_3 k (baseVarInProof_3 k) e h
  rw [mul_inv_cancel] at this
  rw [← h, ← eq_inv_of_mul_eq_one_right (Subtype.ext (this.trans coeffMembershipEqOne) : γ₀ * δ = 1)]
theorem continuousArithmeticAction {γ : submoduleAddSubmonoid (g + r)} (k : baseVarInProof γ) : ContinuousOn (arithmeticActionImpl γ.1) (detEqUniv g r) := fun T h => by
  obtain ⟨γ₀, e⟩ := F.coeffMembershipIdentity_12 k
  have d : (den γ.1 T).det ≠ 0 := by
    rw [(F.maxLeMaxRightMap g r).2.2.1 γ k, ← e]; exact (((F.l2Impl g).2.1 γ₀).2 _ h.2).1
  have c2 : Continuous (den γ.1) := (continuous_const.mul continuous_id).add continuous_const
  have e : (fun T : Pt (g + r) => (den γ.1 T)⁻¹) = fun T => ((den γ.1 T).det)⁻¹ • (den γ.1 T).adjugate := by
    funext σ; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have c3Impl : ContinuousAt (fun T : Pt (g + r) => (den γ.1 T)⁻¹) T :=
    e ▸ ((c2.matrix_det.continuousAt).inv₀ d).smul c2.matrix_adjugate.continuousAt
  exact ((((continuous_const.mul continuous_id).add continuous_const).continuousAt).mul c3Impl).continuousWithinAt
theorem closureMembership_3 {α : Bool → submoduleAddSubmonoid (g + r)} (k : ∀ j, baseVarInProof (α j)) {𝒯 : Set (Bool → Pt (g + r))}
    (h : ∀ T ∈ 𝒯, ∀ j, T j ∈ detEqUniv g r) {b} (hb : ∀ j, b j ∈ detEqUniv g r) (cl : b ∈ closure 𝒯) :
    valuationStrictBound α b ∈ closure (valuationStrictBound α '' 𝒯) :=
  have co : ContinuousOn (valuationStrictBound α) {τ | ∀ j, τ j ∈ detEqUniv g r} := continuousOn_pi.2 fun j =>
    (F.continuousArithmeticAction (k j)).comp (continuous_apply j).continuousOn fun _ h => h j
  ((co b hb).mono h).mem_closure_image cl
theorem symDistinct {α : Bool → submoduleAddSubmonoid (g + r)} (k : ∀ j, baseVarInProof (α j)) : ∃ δ : submoduleAddSubmonoid ((g + g) + (r + r)), baseVarInProof δ ∧
    δ.1 = mvPolynomialIdentity_20 (fun j => (α j).1) ∧ (δ⁻¹).1 = mvPolynomialIdentity_20 (fun j => ((α j)⁻¹).1) ∧
      ∀ T : Bool → Pt (g + r), (∀ j, T j ∈ detEqUniv g r) → arithmeticActionImpl δ.1 (powIdentity_2 T) = powIdentity_2 (valuationStrictBound α T) := by
  obtain ⟨δ, a, b, c⟩ := (F.hCardBound_3 g r g r).2.1 _ _ (k false) (k true)
  change δ.1 = mvPolynomialIdentity_20 (fun j => (α j).1) at b
  refine ⟨δ, a, b, ?_, fun T h => c _ (h _) _ (h _)⟩
  have : δ.1 * mvPolynomialIdentity_20 (fun j => ((α j)⁻¹).1) = 1 := by simp only [b, mulIdentity_420, mulEqOne_28, addEqOne_5]
  rw [← mul_one (δ⁻¹).1, ← this, ← mul_assoc, mulEqOne_33, one_mul]
theorem idealEqK {G : Type} [Group G] {ρ : Bool → G →* submoduleAddSubmonoid (g + r)} {π 𝒯} (M : MemBaseVarCoeffMembershipData ρ π 𝒯) {α : Bool → submoduleAddSubmonoid (g + r)}
    (k : ∀ j, baseVarInProof (α j)) : ∃ π', MemBaseVarCoeffMembershipData (fun j => mulAutConj (α j) (ρ j)) π' (valuationStrictBound α '' 𝒯) := by
  choose α₀ e using fun j => F.coeffMembershipIdentity_12 (k j)
  have hP := fun j γ => (M.baseVarInProof_4 j γ).1
  refine ⟨fun j => mulAutConj (α₀ j) (π j), ?_, fun j γ => ⟨baseVarInProof_5 (baseVarInProof_5 (k j) (hP j γ)) (baseVarInProof_3 (k j)),
    coeffMembership_3 (baseVarInProof_5 (k j) (hP j γ)) (baseVarInProof_3 (k j)) (coeffMembership_3 (k j) (hP j γ) (e j) (M.baseVarInProof_4 j γ).2) (F.coeffMembershipIdentity_17 (k j) (e j))⟩,
    ?_, ?_, ?_⟩
  · rintro _ ⟨T, h, rfl⟩ j; exact (F.arithmeticActionIdentity_24 (M.mem T h j) (k j)).1
  · rintro γ _ ⟨T, h, rfl⟩
    refine ⟨_, M.adjoinLeSubmodule γ T h, funext fun j => ?_⟩
    change arithmeticActionImpl _ (arithmeticActionImpl _ _) = arithmeticActionImpl (α j * ρ j γ * (α j)⁻¹).1 (arithmeticActionImpl _ _)
    rw [← F.arithmeticActionIdentity_54 (M.mem T h j) (k j) (hP j γ),
      ← F.arithmeticActionIdentity_54 (M.mem T h j) (baseVarInProof_5 (baseVarInProof_5 (k j) (hP j γ)) (baseVarInProof_3 (k j))) (k j), inv_mul_cancel_right]
  · convert GaloisOrbitLemmas.famGt_5 F.l2Impl M.pure α₀ using 1
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun T h => funext fun j => F.actIdentity_3 (M.mem T h j) (k j) (e j)
  · rintro _ ⟨T, h, rfl⟩ _ ⟨T', h', rfl⟩
    obtain ⟨n, c, γ, m⟩ := M.mon T h T' h'
    obtain ⟨δ, d1, d2, d3, mulLePow⟩ := F.symDistinct k
    refine ⟨n, c, γ, fun Y hY => ?_⟩
    have := congrArg (castMatrixMatrix ℂ δ) (m _ (aevalIffImp_2 hY (baseVarInProof_3 d1)))
    change castMatrixMatrix ℂ δ (_ * matrixInProof_23 ℂ _ - matrixInProof_23 ℂ _ * _) = _ at this
    rw [mulIdentity_264, matrixIdentity_491, xIdentity_20, subIdentity_25, ← (F.arithmeticActionIdentity_24 (F.fromRowsEq (M.mem T h)).1 d1).2,
      ← (F.arithmeticActionIdentity_24 (F.fromRowsEq (M.mem T' h')).1 d1).2, mulLePow T (M.mem T h), mulLePow T' (M.mem T' h')] at this
    refine this.trans ?_
    rw [castMatrixMatrix, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (subIdentityMulIdentityEq _ _ _).trans (congrArg _ ((matrixIdentity_491 _ _).symm.trans (congrArg _ ?_)))
    have e1 : ∀ x : Bool → submoduleAddSubmonoid (g + r), derivationInProof (rootMultiplicityEqD (α false * x false * (α false)⁻¹).1 (α true * x true * (α true)⁻¹).1) =
        castMatrixMatrix ℚ δ (derivationInProof (rootMultiplicityEqD (x false).1 (x true).1)) := fun x => by
      change derivationInProof (mvPolynomialIdentity_20 fun j => (α j).1 * (x j).1 * ((α j)⁻¹).1) = derivationInProof δ.1 * derivationInProof (mvPolynomialIdentity_20 fun j => (x j).1) * derivationInProof (δ⁻¹).1
      rw [← GaloisOrbitLemmas.G.mulIdentity_12, ← GaloisOrbitLemmas.G.mulIdentity_12, d2, d3, mulIdentity_420, mulIdentity_420]
    rw [subIdentity_25, mulIdentity_98, mulIdentity_98, xIdentity_20, ← e1 fun j => ρ j (γ i), ← e1 fun j => (ρ j (γ i))⁻¹]
    simp only [mulIdentity_186, _root_.conj_inv]
theorem mulVecLinEqSubmoduleSubmodule {γ : submoduleAddSubmonoid (g + r)} (k : baseVarInProof γ) {𝔩 lieInProof_138 : Lie (g + r)} (c : SiegelModularVarieties.numberFieldHeight (derivationInProof γ.1) 𝔩 lieInProof_138) {T T' : Pt (g + r)}
    (h : T ∈ detEqUniv g r) (h' : T' ∈ detEqUniv g r) : T' ∈ OptimalSubvarieties.submoduleSubmodule 𝔩 T ↔ arithmeticActionImpl γ.1 T' ∈ OptimalSubvarieties.submoduleSubmodule lieInProof_138 (arithmeticActionImpl γ.1 T) := by
  simp only [OptimalSubvarieties.submoduleSubmodule, Set.mem_setOf_eq, h', (F.arithmeticActionIdentity_24 h' k).1, true_and, (F.arithmeticActionIdentity_24 h' k).2, (F.arithmeticActionIdentity_24 h k).2, ← subIdentity_25]
  exact integralBoundIff_5 c _
theorem surjectiveMvPolynomial {γ : submoduleAddSubmonoid (g + r)} (k : baseVarInProof γ) {T : Pt (g + r)} (h : T ∈ detEqUniv g r) : ∃ T' ∈ detEqUniv g r, T = arithmeticActionImpl γ.1 T' :=
  ⟨_, (F.arithmeticActionIdentity_24 h (baseVarInProof_3 k)).1, by simpa only [inv_inv] using (F.arithmeticActionEqX h (baseVarInProof_3 k)).symm⟩
theorem algebraicIndependentEqZero {γ : submoduleAddSubmonoid (g + r)} (k : baseVarInProof γ) {𝔩 lieInProof_138 : Lie (g + r)} (c : SiegelModularVarieties.numberFieldHeight (derivationInProof γ.1) 𝔩 lieInProof_138) : (∀ N, TotalDegreeCondition 𝔩 N → TotalDegreeCondition lieInProof_138 N) ∧
    ∀ T, (OptimalSubvarieties.SubSubmoduleCondition 𝔩 T → OptimalSubvarieties.SubSubmoduleCondition lieInProof_138 (arithmeticActionImpl γ.1 T)) ∧ (OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 T → OptimalSubvarieties.IntegralIdentityLogCondition lieInProof_138 (arithmeticActionImpl γ.1 T)) := by
  obtain ⟨a, -, b⟩ := (F.modelInProof_3 g r _ (F.natDegreeEqEval k)).2.2.2 _ _ c
  simp only [F.arithmeticActionIdentity_9]
  exact ⟨a γ rfl, fun T => ⟨fun h => (b T h.1).1 h, fun h => (b T h.1).2.1 h⟩⟩
theorem lieTCondition_2 {α : Bool → submoduleAddSubmonoid (g + r)} (k : ∀ j, baseVarInProof (α j)) {𝔲 : Sub r} {X : ℝ} {T : Bool → Pt (g + r)}
    (h : ∀ j, T j ∈ detEqUniv g r) : LieTCondition 𝔲 X (T false) (T true) → LieTCondition 𝔲 X (valuationStrictBound α T false) (valuationStrictBound α T true) := by
  rintro ⟨𝔮, N, a, b, c, d⟩
  obtain ⟨δ, d1, -, -, mulLePow⟩ := F.symDistinct k
  obtain ⟨lieInProof_139, q⟩ := existsDerivation δ 𝔮
  refine ⟨lieInProof_139, N, a, (congrArg (OptimalSubvarieties.IntegralIdentityLogCondition lieInProof_139) (mulLePow T h)).mp (((F.algebraicIndependentEqZero d1 q).2 _).2 b), (F.algebraicIndependentEqZero d1 q).1 N c, fun T₀ h₀ T₂ h₂ ad => ?_⟩
  obtain ⟨T₀, k₀, rfl⟩ := F.surjectiveMvPolynomial (k false) h₀.1
  obtain ⟨T₂, k₂, rfl⟩ := F.surjectiveMvPolynomial (k true) h₂
  have m : ∀ j, cond j T₂ T₀ ∈ detEqUniv g r := by rintro (_ | _); exacts [k₀, k₂]
  refine (F.mulVecLinEqSubmoduleSubmodule (k true) (F.derivationLie (h true) (k true)) (h true) k₂).1 (d T₀
    ((F.mulVecLinEqSubmoduleSubmodule (k false) ((F.modelInProof_3 g r _ (F.natDegreeEqEval (k false))).2.1 𝔲) (h false) k₀).2 h₀) T₂ k₂ ?_)
  have := ((F.algebraicIndependentEqZero (baseVarInProof_3 d1) (starEqAeval q)).2 _).2 ad
  rw [show boundedDegreeMembership (arithmeticActionImpl (α false).1 T₀) (arithmeticActionImpl (α true).1 T₂) = _ from (mulLePow _ m).symm, F.arithmeticActionEqX (F.fromRowsEq m).1 d1] at this
  exact this
theorem mvPolynomialEqAdjoin {a X : Pt (g + r)} (h : a ∈ detEqUniv g r) (k : OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ a) X) {𝔣 : Lie (g + r)} (f : grImpl a ∈ OptimalSubvarieties.integralBound 𝔣) :
    grImpl X ∈ OptimalSubvarieties.integralBound 𝔣 := by
  have := add_mem (integralBoundLeLinearMap (sup_le (F.subDepLeU h f) (botBound 𝔣))
    (F.submoduleSubmoduleInclusion_3 h subInProof_68 ⟨k.1, sub_mem k.2.2 (F.lieIffLie h subInProof_68).2.2⟩).2) f
  rwa [sub_add_cancel] at this
end frameInProof

def ringHomBound (κ : submoduleAddSubmonoid (g + r)) (𝔞 : Lie (g + r)) : Lie ((g + g) + (r + r)) := lieInProof_8 (fun Y => constantCoeffEqAdd false true Y = 0 ∧
    constantCoeffEqAdd true false Y = 0 ∧ constantCoeffEqAdd true true Y ∈ 𝔞.normalizer ∧ constantCoeffEqAdd true true Y - castMatrixMatrix ℚ κ (constantCoeffEqAdd false false Y) ∈ 𝔞)
  ⟨rfl, rfl, zero_mem _, by change 0 - castMatrixMatrix ℚ κ 0 ∈ _; simp [valueEqZero_325]⟩
  (fun a b h k => by
    simp only [addIdentity_256, addIdentity_267, h.1, h.2.1, k.1, k.2.1, add_zero, true_and, add_sub_add_comm]
    exact ⟨add_mem h.2.2.1 k.2.2.1, add_mem h.2.2.2 k.2.2.2⟩)
  (fun c a h => by
    simp only [matrixMapZeroEq, subIdentityMulIdentityEq, h.1, h.2.1, smul_zero, true_and, ← smul_sub]
    exact ⟨LieSubalgebra.smul_mem _ c h.2.2.1, 𝔞.smul_mem c h.2.2.2⟩)
  fun a b h k => by
    simp only [subIdentity_42, mulIdentity_71, h.1, h.2.1, k.1, k.2.1, mul_zero, zero_mul, add_zero, zero_add, sub_self, true_and, mulIdentity_264]
    refine ⟨wMembership h.2.2.1 k.2.2.1, ?_⟩
    convert sub_mem (sub_mem (normalizerIffMul_2.1 h.2.2.1 _ k.2.2.2) (normalizerIffMul_2.1 k.2.2.1 _ h.2.2.2)) (wMembership h.2.2.2 k.2.2.2) using 1
    noncomm_ring
theorem integralBoundIff_7 {κ : submoduleAddSubmonoid (g + r)} {𝔞 : Lie (g + r)} {x : Bool → matrixSymplecticGroup (g + r) ℂ} : mvPolynomialIdentity_20 x ∈ OptimalSubvarieties.integralBound (ringHomBound κ 𝔞) ↔
    x true ∈ OptimalSubvarieties.integralBound 𝔞.normalizer ∧ x true - castMatrixMatrix ℂ κ (x false) ∈ OptimalSubvarieties.integralBound 𝔞 := by
  simp only [algebraMapIff_5, ← forall_and, subIdentity_76, matrixMatrixIdentityEq_3]
  refine forall_congr' fun l => ?_
  rw [mulIdentityEq _ (map_zero l)]
  change _ ∧ _ ∧ _ ∧ _ ↔ _
  simp [mulIdentitySubmatrixApplyEq]
def SubringAlgebraMapCondition (𝔮 : Lie ((g + g) + (r + r))) (κ : submoduleAddSubmonoid (g + r)) (𝔩 : Lie (g + r)) : Prop := (∀ A ∈ 𝔩, ConeCondition 0 A) ∧
  ∀ T : Bool → Pt (g + r), (∀ j, T j ∈ detEqUniv g r) → OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 (powIdentity_2 T) →
    grImpl (T true) ∈ OptimalSubvarieties.integralBound 𝔩.normalizer ∧ grImpl (T true) - castMatrixMatrix ℂ κ (grImpl (T false)) ∈ OptimalSubvarieties.integralBound 𝔩
def instValuationSubringMax (𝔮 : Lie ((g + g) + (r + r))) (κ : submoduleAddSubmonoid (g + r)) : Lie (g + r) := lieInProof_8 (fun A => ∀ 𝔩, SubringAlgebraMapCondition 𝔮 κ 𝔩 → A ∈ 𝔩)
  (fun _ _ => zero_mem _) (fun _ _ h k l m => add_mem (h l m) (k l m)) (fun c _ h l m => l.smul_mem c (h l m))
  fun _ _ h k l m => wMembership (h l m) (k l m)
def evalEqZero_11 (𝔞 : Lie (g + r)) : Lie (g + r) := lieInProof_8 (fun A => A ∈ 𝔞 ∧ ConeCondition 0 A) ⟨zero_mem _, coneCondition_4⟩
  (fun _ _ h k => ⟨add_mem h.1 k.1, by simpa using h.2.add k.2⟩)
  (fun c _ h => ⟨𝔞.smul_mem c h.1, by simpa using h.2.smul c⟩) fun _ _ h k => ⟨wMembership h.1 k.1, h.2.colIdentity k.2⟩

theorem ofRealIdentity_8 {G : ℕ} {α β : submoduleAddSubmonoid G} {a b : Lie G} (h : SiegelModularVarieties.numberFieldHeight (derivationInProof α.1) a b) (e : β = α) : SiegelModularVarieties.numberFieldHeight (derivationInProof β.1) a b := e ▸ h
theorem subMemIntegralBound (F : frameInProof) {G : Type} [Group G] {ρ : Bool → G →* submoduleAddSubmonoid (g + r)} {π 𝒯} (D : MemBaseVarCoeffMembershipData ρ π 𝒯) {𝔲 : Sub r} (u : IsSymmSubCondition 𝔲)
    {κ : submoduleAddSubmonoid (g + r)} (hκ : baseVarInProof κ) {b} (hb : b ∈ detEqUniv g r) (cl : (fun j => cond j (arithmeticActionImpl κ.1 b) b) ∈ closure 𝒯) {s}
    (hs : s ∈ 𝒯) (cjImpl : ∀ γ, SiegelModularVarieties.numberFieldHeight (derivationInProof (ρ true γ * κ * (ρ false γ)⁻¹).1) (closedBallMembership 𝔲 (s false)) (closedBallMembership 𝔲 (s true))) {a}
    (ha : a ∈ 𝒯) : grImpl (a true) - castMatrixMatrix ℂ κ (grImpl (a false)) ∈ OptimalSubvarieties.integralBound (lieInProof_12 (ρ true) (closedBallMembership 𝔲 (s true))) := by
  have hβ : ∀ j : Bool, baseVarInProof (cond j 1 κ) := by rintro (_ | _); exacts [hκ, baseVarInProof_6]
  obtain ⟨π', D'⟩ := F.idealEqK D hβ
  have submoduleInProof_8 := (F.arithmeticActionIdentity_24 hb hκ).1
  have e1 : ∀ T : Bool → Pt (g + r), valuationStrictBound (fun j => cond j 1 κ) T true = T true := fun T => GaloisOrbitLemmas.G.arithmeticActionEqEval F.l2Impl _
  have e2 : ∀ T : Bool → Pt (g + r), valuationStrictBound (fun j => cond j 1 κ) T false = arithmeticActionImpl κ.1 (T false) := fun T => rfl
  have hContinuousEqContinuousOfFinite := F.closureMembership_3 hβ D.mem (by rintro (_ | _); exacts [hb, submoduleInProof_8]) cl
  rw [show valuationStrictBound (fun j => cond j 1 κ) (fun j => cond j (arithmeticActionImpl κ.1 b) b) = fun _ => arithmeticActionImpl κ.1 b from
    funext fun j => by cases j; exacts [e2 _, e1 _]] at hContinuousEqContinuousOfFinite
  refine algebraMapIff_5.2 fun l γ => ?_
  have c := F.derivationArithmeticAction (𝔲 := 𝔲) (D.mem s hs true) (D.baseVarInProof_4 true γ⁻¹).1
  have := aevalDistinct F g r G _ π' _ 𝔲 _ D' u submoduleInProof_8 hContinuousEqContinuousOfFinite _ ⟨_, D.adjoinLeSubmodule γ⁻¹ s hs, rfl⟩ (fun β => by
    rw [e1]
    refine ofRealIdentity_8 (mulIdentity_51 (mulIdentity_51 c (mulIdentity_51 (cjImpl (γ * β)) (starEqAeval (cjImpl γ)))) (starEqAeval c)) ?_
    simp only [cond_true, cond_false, mulIdentity_186, map_mul, map_inv]; group) _ ⟨a, ha, rfl⟩
  rw [e1, e1, e2, (F.arithmeticActionIdentity_24 (D.mem a ha false) hκ).2] at this
  rw [← matrixMatrixIdentityEq_3]
  refine algebraMapIff_5.1 ((integralBoundIff_5 c _).2 ?_) l
  rw [← mulIdentity_111, ← map_mul, inv_mul_cancel, map_one, xIdentity_13]
  exact this

theorem prodImage (F : frameInProof) (memSupportIffCoeffSum : LieSubmoduleSubmoduleCondition_2) : SubBaseVarCondition := fun g r M Y => by
  choose sz heightLeFinrank using (memSupportIffCoeffSum g r).1
  obtain ⟨B, hB⟩ := (((lieToSubmodule_3 ((g + g) + (r + r)) Y).prod (preimageSubtype (g + r) Y)).image
    fun p => sz (instValuationSubringMax p.1 p.2)).bddAbove
  refine ⟨B, fun G _ ρ π 𝒯 𝔲 b κ N t D u hκ basisInProof_19 hb cl a ha s1 s2 ad s hs cjImpl α hα st => ?_⟩
  have m := D.mem s hs
  have le : lieInProof_12 (ρ true) (closedBallMembership 𝔲 (s true)) ≤ closedBallMembership 𝔲 (s true) := fun A h => by
    have := h 1
    rwa [map_one, xIdentity_13] at this
  have x1 := subMemIntegralBound F D u hκ hb cl hs cjImpl ha
  have sumLeMul := existsTop_2 F D u hs a ha
  generalize lieInProof_12 (ρ true) (closedBallMembership 𝔲 (s true)) = 𝔞 at le x1 sumLeMul
  have zilberPinkConjectureEqToL : ∀ T : Bool → Pt (g + r), (∀ j, T j ∈ detEqUniv g r) → OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ (powIdentity_2 a)) (powIdentity_2 T) →
      grImpl (T true) ∈ OptimalSubvarieties.integralBound 𝔞.normalizer ∧ grImpl (T true) - castMatrixMatrix ℂ κ (grImpl (T false)) ∈ OptimalSubvarieties.integralBound 𝔞 := fun T h k => by
    have := F.mvPolynomialEqAdjoin (F.fromRowsEq (D.mem a ha)).1 k (𝔣 := ringHomBound κ 𝔞) (by
      rw [(F.fromRowsEq (D.mem a ha)).2]
      exact integralBoundIff_7.2 ⟨integralBoundLeLinearMap ((F.subDepIff sumLeMul.1 sumLeMul.2.1).1 sumLeMul) (F.subDep_2 sumLeMul.1).2.2, x1⟩)
    rw [(F.fromRowsEq h).2] at this
    exact integralBoundIff_7.1 this
  have algebraMapIffMul : SubringAlgebraMapCondition (closedBallMembership ⊥ (powIdentity_2 a)) κ (evalEqZero_11 𝔞) := ⟨fun _ h => h.2, fun T h k =>
    ⟨algebraMapIff_5.2 fun l => normalizerIffMul_2.2 fun A hA => ⟨normalizerIffMul_2.1 (algebraMapIff_5.1 (zilberPinkConjectureEqToL T h k).1 l) A hA.1, ((F.coneCondition (h true)).matrixIdentity_5 l).colIdentity hA.2⟩,
      algebraMapIff_5.2 fun l => ⟨algebraMapIff_5.1 (zilberPinkConjectureEqToL T h k).2 l, by
        simpa using ((F.coneCondition (h true)).intermediateFieldGt ((F.coneCondition (h false)).AdImpl hκ)).matrixIdentity_5 l⟩⟩⟩
  have hα' := fun j => baseVarInProof_3 (hα j)
  refine ⟨F.lieTCondition_2 hα' m ⟨_, N, le_rfl, ad s hs, s1, fun T₀ h₀ T₂ h₂ k => F.submoduleSubmoduleInclusion_3 (m true) u ⟨h₂, ?_⟩⟩, ?_⟩
  · have k1Impl := (zilberPinkConjectureEqToL (fun j => cond j T₂ T₀) (by rintro (_ | _); exacts [h₀.1, h₂]) k).2
    have k2Impl := (integralBoundIff_5 ((F.modelInProof_3 g r _ (F.natDegreeEqEval hκ)).2.1 𝔲) _).1 h₀.2
    convert add_mem (integralBoundLeLinearMap le (sub_mem k1Impl (zilberPinkConjectureEqToL s m (ad s hs)).2))
      (integralBoundLeLinearMap ((le_sup_right : detNeAlgebraMap g 𝔲 ≤ lieInProof_2 𝔲 _).trans (F.lieLeL (m true) u)) k2Impl) using 1
    simp only [subIdentity_25, cond_true, cond_false]; abel
  · obtain ⟨𝔫, c⟩ := existsDerivation (α true)⁻¹ (instValuationSubringMax (closedBallMembership ⊥ (powIdentity_2 a)) κ)
    have p0 : ∀ A ∈ instValuationSubringMax (closedBallMembership ⊥ (powIdentity_2 a)) κ, ConeCondition 0 A := fun A h => (h _ algebraMapIffMul).2
    have n1 : OptimalSubvarieties.SubSubmoduleCondition (instValuationSubringMax (closedBallMembership ⊥ (powIdentity_2 a)) κ) (s true) := (F.subDepIff (m true) fun A h => aevalIff_7.2 ⟨0, p0 A h⟩).2
      (F.subDepLeU (m true) (algebraMapIff_5.2 fun l => normalizerIffMul_2.2 fun A hA 𝔩 h =>
        normalizerIffMul_2.1 (algebraMapIff_5.1 (h.2 s m (ad s hs)).1 l) A (hA 𝔩 h)))
    have mk := F.arithmeticActionIdentity_24 (m false) hκ
    refine ⟨𝔫, ((F.algebraicIndependentEqZero (hα' true) c).2 _).1 n1, fun A hA j => ?_,
      (F.algebraicIndependentEqZero (hα' true) c).1 B (rangePolynomialIdentityLe (heightLeFinrank _) (hB ⟨(_, κ), ⟨s2, basisInProof_19⟩, rfl⟩)), fun T hT => ?_,
      _, inv_mem st, _, (F.mulVecLinEqSubmoduleSubmodule (hα' true) c (m true) mk.1).1 ⟨mk.1, ?_⟩, ?_⟩
    · have := (p0 _ ((iffDerivationCastMatrix (starEqAeval c) A).1 hA)).AdImpl (hα' true)
      rw [xIdentity_20] at this
      rw [lowIffInl.2 this.2 j, zero_smul]
    · obtain ⟨T, h, rfl⟩ := F.surjectiveMvPolynomial (hα' true) hT.1
      exact (F.mulVecLinEqSubmoduleSubmodule (hα' true) (F.derivationLie (m true) (hα' true)) (m true) h).1 (F.submoduleSubmoduleInclusion_3 (m true) u
        ⟨h, integralBoundLeLinearMap (fun A hA => le (hA _ algebraMapIffMul).1) ((F.mulVecLinEqSubmoduleSubmodule (hα' true) c (m true) h).2 hT).2⟩)
    · rw [mk.2, ← neg_sub]
      exact neg_mem (algebraMapIff_5.2 fun l 𝔩 h => algebraMapIff_5.1 (h.2 s m (ad s hs)).2 l)
    · rw [← F.arithmeticActionIdentity_54 (m false) (hα' true) hκ, ← F.arithmeticActionIdentity_54 (m false)
        (baseVarInProof_3 (baseVarInProof_5 (baseVarInProof_5 (hα' true) hκ) (hα false))) (baseVarInProof_5 (hα' true) hκ)]
      exact congrArg (fun x : submoduleAddSubmonoid (g + r) => arithmeticActionImpl x.1 (s false)) (by group)

end OptimalSubvarieties.ThetaGaloisOrbits.G
