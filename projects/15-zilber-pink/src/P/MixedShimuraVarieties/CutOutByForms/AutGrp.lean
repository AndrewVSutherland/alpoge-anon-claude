import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.CutOutByForms.SEqMvPolynomial
import P.MixedShimuraVarieties.MixedShimuraData.Forms
import P.MixedShimuraVarieties.ThetaFormComparison.StarRankTranspose
import P.PureShimuraBounds.AlgebraicPointConditions.TransitionMap
import P.PureShimuraBounds.AlgebraicPointConditions.QuotientGroupBdd

set_option autoImplicit false
noncomputable section
namespace MixedShimura.AddDenDvdLcmSInterSubsetOfMemTheory
open Matrix Complex PureShimura PureShimura.L MixedShimura.mvPolynomialInProof_2 Set
open MixedShimura.SeparatingForms (EncArrTopEncData ValuationAlgebraMapCondition isForm_8)
open PureShimuraBounds.B.toLexInProof (MvPolynomialTotalDegreeCondition intermediateFieldInProof_8 SubmoduleNcardCondition)
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial ClosedMinimalCondition)
open SiegelModularVarieties.F (inrBound)
variable {n : ℕ} {D : Datum n} {μ₀ μ : MatrixMvPolynomialCondition n ℂ} {Γ Γ' N : Subgroup (memPts n)} {γ : memPts n} {k k' a a' b b' δ δ' i R : ℕ} {χ χ' : MatrixMvPolynomialCondition n ℚ}
  {f f' : FrameMatrix D μ₀ → ℂ} {B B' : FrameMatrix D μ₀} {V : Set (MatrixMvPolynomialCondition n ℂ)}

theorem elimLeRfl {A : Type} {C S : Set A → Prop} {K K' : ℕ → Set A → Prop} {F F' : ℕ → ℕ} (φ ψ : ℕ → ℕ)
    (a : ∀ δ δ' V, φ δ ≤ δ' → K δ V → K' δ' V) (b : ∀ δ V, K' δ V → K (ψ δ) V) (l : ∀ x, x ≤ φ x) (h : SubmoduleNcardCondition C S K F)
    (m : ∀ δ, φ (F (ψ δ)) ≤ F' δ) : SubmoduleNcardCondition C S K' F' := fun V v => ⟨(h V v).1.elim fun δ k => ⟨_, a δ _ V le_rfl k⟩, fun δ k =>
  have := (h V v).2 _ (b δ V k)
  ⟨this.1, this.2.1.trans ((l _).trans (m δ)), fun W o => (this.2.2 W o).imp fun Z z => ⟨a _ _ Z (m δ) z.1, z.2⟩⟩⟩
theorem setHasMaximalIffNoetherianIs {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) : ClosedMinimalCondition X (SiegelModularVarieties.F.isHomogeneousIdentity θ) := fun 𝒞 ne cl => by
  obtain ⟨_, ⟨W, w, rfl⟩, m⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian (MvPolynomial κ ℂ) (MvPolynomial κ ℂ))
    ((fun W => ⨅ x ∈ W, RingHom.ker (MvPolynomial.eval (θ x))) '' 𝒞) (ne.image _)
  refine ⟨W, w, fun Y y l x u => by_contra fun z => ?_⟩
  obtain ⟨_, ⟨_, P, -, -, rfl⟩, p, q⟩ := (closedIffMvPolynomial.1 (cl Y y)).2 x ((closedIffMvPolynomial.1 (cl W w)).1 u) z
  refine m _ ⟨Y, y, rfl⟩ (lt_of_le_not_ge (biInf_mono l) fun e => p ?_)
  exact (e.trans (biInf_le _ u)) (by simpa only [Submodule.mem_iInf, RingHom.mem_ker] using q)
def FormsEmbCondition : Prop := ValuationSubringIsTranscendenc fun _ D μ₀ => ∀ Γ, DimCondition D μ₀ Γ → ClosedMinimalCondition (hermitianDomain D μ₀) (forms D μ₀ Γ)
theorem embSubMembership (mu : OptimalSubvarieties.SubIsSymmCondition_2) (boundedDegreePolynomial : SubringBaseCondition) (emb : MinpolyIdentityFinrankCondition) (grp : AddSubgroupMatrixCondition) (evalGt : InfinitePlaceClosedCondition) (aut : SubfieldCountableCondition) (psImpl : ClosedFormsCondition) : FormsEmbCondition := fun n D μ₀ p Γ a => by
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := subMembership (subMembership (grp n D μ₀ p g r B 𝔲 e) (evalGt g)) (mu g)
  obtain ⟨⟨⟨Γ₀, gp⟩, evalGt⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.subIsSymm.1
  obtain ⟨_, θ, _, bs⟩ := boundedDegreePolynomial B.D _ (mul_pos three_pos M0) (dvd_mul_right 3 M)
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a gp.1
  exact fun 𝒞 ne cl => (valuationIdentity_6 aut psImpl p gp.1 b (l.trans inf_le_right) nm).finClosed (fun 𝒞 ne cl => setHasMaximalIffNoetherianIs _ _ 𝒞 ne fun Y y =>
    evalGt r 𝔲 𝒟 (dvd_mul_right 3 M) B _ _ _ bs n D μ₀ e Γ₀ p gp Y (cl Y y)) 𝒞 ne fun Y y =>
      (((valuationIdentity_6 aut psImpl p a b (l.trans inf_le_left) nm).cl Y).1 (cl Y y)).1

def CoeffWeightedHomogeneousComponent (a b : ℕ) (χ : MatrixMvPolynomialCondition n ℚ) : Prop := ∀ i, (χ i).den ∣ a ∧ |χ i| ≤ b
def subringInProof_5 (Γ : Subgroup (memPts n)) (a b : ℕ) (f : FrameMatrix D μ₀ → ℂ) : Prop :=
  ∃ k ≤ b, ∃ χ, f ∈ Submodule.span ℂ {F | ∃ χ', IsForm D μ₀ Γ k χ' F ∧ ValuationAlgebraMapCondition D χ' χ ∧ CoeffWeightedHomogeneousComponent a b χ'}
variable (D μ₀ Γ δ) in
def submoduleZMod_8 : Set (MatrixMvPolynomialCondition n ℂ → ℂ) := {F | ∃ f : FrameMatrix D μ₀ → ℂ, subringInProof_5 Γ δ.factorial δ f ∧ ∀ μ B, IsFrame D μ₀ μ B → (F μ = 0 ↔ f B = 0)}
variable (D μ₀ Γ δ) in
def K : Set (MatrixMvPolynomialCondition n ℂ) → Prop := SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (submoduleZMod_8 D μ₀ Γ δ)
theorem mulEqZero (q : ℚ) : (q.num.natAbs : ℚ) = |q| * q.den := by
  rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
theorem factorialInProof_109 (h : MixedShimuraBounds.matrixInProof_38 δ χ) : CoeffWeightedHomogeneousComponent δ.factorial δ χ := fun i => ⟨Nat.dvd_factorial (χ i).den_pos (h i).2,
  ((le_mul_of_one_le_right (abs_nonneg _) (Nat.one_le_cast.2 (χ i).den_pos)).trans_eq (mulEqZero _).symm).trans (Nat.cast_le.2 (h i).1)⟩
theorem CoeffWeightedHomogeneousComponent.ht (h : CoeffWeightedHomogeneousComponent δ.factorial δ χ) (l : (δ + 1).factorial ≤ δ') : MixedShimuraBounds.matrixInProof_38 δ' χ := fun i =>
  have d := Nat.le_of_dvd δ.factorial_pos (h i).1
  ⟨(Nat.cast_le (α := ℚ).1 ((mulEqZero _).trans_le ((mul_le_mul (h i).2 (Nat.cast_le.2 d) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq
    (Nat.cast_mul _ _).symm))).trans ((Nat.mul_le_mul_right _ δ.le_succ).trans l), d.trans ((Nat.factorial_le δ.le_succ).trans l)⟩
theorem subringInProof_5.mono (h : subringInProof_5 Γ a b f) (d : a ∣ a') (l : b ≤ b') : subringInProof_5 Γ a' b' f :=
  let ⟨k, u, χ, s⟩ := h
  ⟨k, u.trans l, χ, Submodule.span_mono (by exact fun _ ⟨χ', x, y, z⟩ => ⟨χ', x, y, fun i => ⟨(z i).1.trans d, (z i).2.trans (Nat.cast_le.2 l)⟩⟩) s⟩
theorem subringInProof_5.map (s : subringInProof_5 Γ a b f) (L : (FrameMatrix D μ₀ → ℂ) →ₗ[ℂ] (FrameMatrix D μ₀ → ℂ)) (h : ∀ k χ F, IsForm D μ₀ Γ k χ F → IsForm D μ₀ Γ' k χ (L F)) :
    subringInProof_5 Γ' a b (L f) :=
  let ⟨k, u, χ, s⟩ := s
  ⟨k, u, χ, Submodule.mem_comap.1 (Submodule.span_le.2 (by exact fun _ ⟨χ', x, y⟩ => Submodule.subset_span ⟨χ', h _ _ _ x, y⟩) s)⟩
theorem isForm (g : IsForm D μ₀ Γ k χ f) (g' : IsForm D μ₀ Γ k' χ' f') : IsForm D μ₀ Γ (k + k') (χ + χ') (f * f') :=
  have s := (SeparatingForms.indexIsForm (SeparatingForms.indexBdd g)).mul (SeparatingForms.indexIsForm (SeparatingForms.indexBdd g'))
  ⟨s.holo, fun μ B v => s.wt B ⟨μ, v⟩, fun γ c μ B v => congrArg₂ (· * ·) (g.inv γ c μ B v) (g'.inv γ c μ B v),
    fun t u μ B v => s.index t u B ⟨μ, v⟩, fun μ B v =>
      let ⟨_, c⟩ := g.bdd μ B v; let ⟨_, c'⟩ := g'.bdd μ B v; ⟨_, fun q t => norm_mul_le_of_le (c q t) (c' q t)⟩⟩
theorem subringInProof_5.mul (h : subringInProof_5 Γ a b f) (h' : subringInProof_5 Γ a b' f') : subringInProof_5 Γ a (b + b') (f * f') := by
  obtain ⟨k, u, χ, s⟩ := h
  obtain ⟨k', u', χ', s'⟩ := h'
  refine ⟨k + k', add_le_add u u', χ + χ', Submodule.span_mono ?_ ((Submodule.span_mul_span _ _ _).le (Submodule.mul_mem_mul s s'))⟩
  rintro _ ⟨F, ⟨ψ, x, y, z⟩, F', ⟨ψ', x', y', z'⟩, rfl⟩
  exact ⟨_, isForm x x', fun t v => by rw [add_dotProduct, add_dotProduct, y t v, y' t v], fun i =>
    ⟨(Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (z i).1 (z' i).1), (abs_add_le _ _).trans ((add_le_add (z i).2 (z' i).2).trans_eq
      (Nat.cast_add _ _).symm)⟩⟩
theorem subringGtMatrix : subringInProof_5 Γ a 0 (1 : FrameMatrix D μ₀ → ℂ) :=
  have s := SeparatingForms.mvPowerSeries_2.c (D := D) (μ₀ := μ₀) 1
  ⟨0, le_rfl, 0, Submodule.subset_span ⟨0, ⟨s.holo, fun μ B v => s.wt B ⟨μ, v⟩, fun _ _ _ _ _ => rfl, fun t u μ B v => s.index t u B ⟨μ, v⟩,
    fun _ _ _ => ⟨_, fun _ _ => (le_rfl : ‖(1 : ℂ)‖ ≤ _)⟩⟩, fun _ _ => rfl, fun _ => ⟨one_dvd _, by simp⟩⟩⟩
theorem subringMembership_17 {ι : Type} (s : Finset ι) {f : ι → FrameMatrix D μ₀ → ℂ} (h : ∀ i, subringInProof_5 Γ a b (f i)) : subringInProof_5 Γ a (s.card * b) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using subringGtMatrix
  | cons i s n e => rw [Finset.card_cons, Finset.prod_cons, add_one_mul, add_comm]; exact (h i).mul e
theorem subringInProof_5.mulEqSubring (h : subringInProof_5 Γ a b f) : ∃ k ≤ b, ∃ (s : Finset (MatrixMvPolynomialCondition n ℚ)) (g : MatrixMvPolynomialCondition n ℚ → FrameMatrix D μ₀ → ℂ),
    (∀ χ ∈ s, CoeffWeightedHomogeneousComponent a b χ ∧ IsForm D μ₀ Γ k χ (g χ) ∧ ∀ χ' ∈ s, ValuationAlgebraMapCondition D χ χ') ∧ ∀ B, f B = ∑ χ ∈ s, g χ B := by
  classical
  obtain ⟨k, u, χ, h⟩ := h
  obtain ⟨m, c, F, rfl⟩ := Submodule.mem_span_set'.1 h
  choose ψ x y z using fun j => (F j).2
  refine ⟨k, u, Finset.univ.image ψ, fun χ B => ∑ j with ψ j = χ, (c j • (F j).1) B, fun χ v => ⟨?_, fromBlocksIdentity_3 _ fun j w => ?_, fun χ' v' t w => ?_⟩,
    fun B => (Finset.sum_apply _ _ _).trans (Finset.sum_fiberwise_of_maps_to (fun j w => Finset.mem_image_of_mem _ w) _).symm⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 v
    exact z j
  · obtain ⟨-, rfl⟩ := Finset.mem_filter.1 w
    simpa using isForm_8 (x j) (x j) (c j) 0
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 v
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 v'
    exact (y j t w).trans (y j' t w).symm
theorem eqEmptyOrNonemptyElimSubset : MixedShimuraBounds.formsLe D μ₀ Γ δ ⊆ submoduleZMod_8 D μ₀ Γ δ := fun _ ⟨k, u, s, g, x, y⟩ =>
  ⟨∑ χ ∈ s, g χ, ⟨k, u, s.eq_empty_or_nonempty.elim (fun e => ⟨0, by rw [e]; exact zero_mem _⟩) fun ⟨χ, v⟩ =>
    ⟨χ, sum_mem fun χ' w => Submodule.subset_span ⟨χ', (x χ' w).2.1, (x χ' w).2.2 χ v, factorialInProof_109 (x χ' w).1⟩⟩⟩,
      fun μ B v => (y μ B v).trans (by rw [Finset.sum_apply])⟩
theorem leSuccSelfLeFactorialSubset (l : (δ + 1).factorial ≤ δ') : submoduleZMod_8 D μ₀ Γ δ ⊆ MixedShimuraBounds.formsLe D μ₀ Γ δ' := fun _ ⟨_, h, y⟩ =>
  let ⟨k, u, s, g, x, e⟩ := h.mulEqSubring
  ⟨k, u.trans (δ.le_succ.trans ((Nat.self_le_factorial _).trans l)), s, g, fun χ v => ⟨(x χ v).1.ht l, (x χ v).2⟩,
    fun μ B v => (y μ B v).trans (by rw [e])⟩
theorem monoFactorialDvdFactorialSubset (l : δ ≤ δ') : submoduleZMod_8 D μ₀ Γ δ ⊆ submoduleZMod_8 D μ₀ Γ δ' := fun _ ⟨f, h, y⟩ => ⟨f, h.mono (Nat.factorial_dvd_factorial l) l, y⟩
theorem formsInclusion : submoduleZMod_8 D μ₀ Γ δ ⊆ forms D μ₀ Γ := fun _ h =>
  let ⟨k, _, s, g, x, y⟩ := leSuccSelfLeFactorialSubset le_rfl h; ⟨k, s, g, fun χ v => (x χ v).2, y⟩
theorem fMembership_46 {F} (h : F ∈ forms D μ₀ Γ) : ∃ δ, F ∈ submoduleZMod_8 D μ₀ Γ δ := by
  obtain ⟨k, s, g, x, y⟩ := h
  obtain ⟨m, z⟩ := (((s ×ˢ Finset.univ).image fun p : _ × Fin n => max (p.1 p.2).num.natAbs (p.1 p.2).den).finite_toSet).bddAbove
  exact ⟨max k m, eqEmptyOrNonemptyElimSubset ⟨k, le_max_left _ _, s, g, fun χ v => ⟨fun i => max_le_iff.1 ((z (Finset.mem_image_of_mem _
    (Finset.mk_mem_product v (Finset.mem_univ i)))).trans (le_max_right _ _)), x χ v⟩, y⟩⟩
theorem addBound_2 (h : ClosedMinimalCondition (hermitianDomain D μ₀) (forms D μ₀ Γ)) : MvPolynomialTotalDegreeCondition (SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (forms D μ₀ Γ)) (K D μ₀ Γ) := by
  refine ⟨fun ⟨T, t, e⟩ => ⟨T, t.trans formsInclusion, e⟩, ?_, fun l ⟨T, t, e⟩ => ⟨T, t.trans (monoFactorialDvdFactorialSubset l), e⟩⟩
  rintro _ ⟨T, t, rfl⟩
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h (range fun δ : ℕ => {μ ∈ hermitianDomain D μ₀ | ∀ F ∈ T ∩ submoduleZMod_8 D μ₀ Γ δ, F μ = 0}) (range_nonempty _) (by
    rintro _ ⟨δ, rfl⟩
    exact ⟨_, inter_subset_left.trans t, rfl⟩)
  refine ⟨δ, _, inter_subset_right, Subset.antisymm (fun J a => ⟨a.1, fun f b => a.2 f b.1⟩) fun J a => ⟨a.1, fun f b => ?_⟩⟩
  obtain ⟨k, z⟩ := fMembership_46 (t b)
  exact (m ⟨max δ k, rfl⟩ (fun J a => ⟨a.1, fun f b => a.2 f ⟨b.1, monoFactorialDvdFactorialSubset (le_max_left _ _) b.2⟩⟩) a).2 f ⟨b, monoFactorialDvdFactorialSubset (le_max_right _ _) z⟩

def valuationStrictBound (γ : memPts n) : FrameMatrix D μ₀ → FrameMatrix D μ₀ := SeparatingForms.valuationStrictBound (idealIdentity ℂ γ⁻¹)
theorem mulIdentity_18 (γ β : memPts n) (B : FrameMatrix D μ₀) : valuationStrictBound (γ * β) B = valuationStrictBound γ (valuationStrictBound β B) := by
  rw [valuationStrictBound, _root_.mul_inv_rev, idealIdentityIdentity_2]; exact (SeparatingForms.mulIdentity_18 _ _).symm
theorem invMemSubgroupEq (h : IsForm D μ₀ Γ k χ f) (u : γ ∈ Γ) (v : IsFrame D μ₀ μ B) : f (valuationStrictBound γ B) = f B := h.inv _ (inv_mem u) μ B v
variable (c : EncArrTopEncData D μ₀)
def H : Subgroup (memPts n) where
  carrier := {γ | valuationSubringArithmeticAction D μ₀ γ}
  mul_mem' := fun {γ β} u v => show ArithmeticActionCondition_2 D μ₀ _ by rw [idealIdentityIdentity_2]; exact (c.grp _ _ u v).1
  one_mem' := show ArithmeticActionCondition_2 D μ₀ _ by rw [idealIdentityEqOne]; exact ⟨by simp, by simp, by simp, by simp⟩
  inv_mem' := fun {γ} u => show ArithmeticActionCondition_2 D μ₀ _ by rw [← inv_eq_right_inv (idealIdentityIdentity γ).1]; exact (c.grp _ _ u u).2
variable {c}
theorem finrankIdentity (h : γ ∈ H c) (v : IsFrame D μ₀ μ B) : IsFrame D μ₀ (ac γ μ) (valuationStrictBound γ B) := valuationSubringArithmeticAction.finrankIdentity (inv_mem h :) v
theorem isForm_7 (h : γ ∈ H c) (m : ∀ β ∈ Γ', γ * β * γ⁻¹ ∈ Γ) (a : IsForm D μ₀ Γ k χ f) : IsForm D μ₀ Γ' k χ (f ∘ valuationStrictBound γ) :=
  ⟨a.holo.comp (fun B _ => (SeparatingForms.analyticAtGt_8 _ B).analyticWithinAt) fun _ ⟨_, v⟩ => ⟨_, finrankIdentity h v⟩,
    fun _ _ v g d => (congrArg (f · * _) (SeparatingForms.matrixMulAssocEq _)).trans (a.wt _ _ (finrankIdentity h v) g d),
    fun β u _ B v => (congrArg f (show valuationStrictBound γ (valuationStrictBound β⁻¹ B) = valuationStrictBound (γ * β⁻¹ * γ⁻¹) (valuationStrictBound γ B) by
      rw [← mulIdentity_18, ← mulIdentity_18, inv_mul_cancel_right])).trans (invMemSubgroupEq a (m _ (inv_mem u)) (finrankIdentity h v)),
    fun s u _ B v => (congrArg f ((SeparatingForms.mulIdentity_18 _ _).trans ((congrArg (SeparatingForms.valuationStrictBound · B) (valuationSubringArithmeticAction.isUnitIffEval (inv_mem h :) u).symm).trans
      (SeparatingForms.mulIdentity_18 _ _).symm))).trans (a.index s u _ _ (finrankIdentity h v)),
    fun μ B v => (a.bdd μ B v).imp fun _ e b t => (congrArg (‖f ·‖) ((SeparatingForms.mulIdentity_18 _ _).trans (congrArg (SeparatingForms.valuationStrictBound · B) (by
      rw [← idealIdentityIdentity_8]; exact (Matrix.map_mul (f := ofRealHom)).symm)))).trans_le (e _ (c.grp _ _ t (inv_mem h :)).1)⟩
variable (c)
include c
theorem valueEqZero_1310 : K D μ₀ Γ δ V ↔ V ⊆ hermitianDomain D μ₀ ∧ ∀ y B, IsFrame D μ₀ y B → y ∉ V → ∃ f : FrameMatrix D μ₀ → ℂ, subringInProof_5 Γ δ.factorial δ f ∧ f B ≠ 0 ∧
    ∀ x ∈ V, ∀ B', IsFrame D μ₀ x B' → f B' = 0 := by
  classical
  refine closedIffMvPolynomial.trans (and_congr_right fun _ => ⟨fun h y B v z => ?_, fun h y u z => ?_⟩)
  · obtain ⟨F, ⟨f, s, e⟩, p, q⟩ := h y v.1 z
    exact ⟨f, s, mt (e y B v).2 p, fun x u B' w => (e x B' w).1 (q x u)⟩
  obtain ⟨B, v⟩ := c.ex y u
  obtain ⟨f, s, p, q⟩ := h y B v z
  obtain ⟨k, -, t, g, x, e⟩ := s.mulEqSubring
  refine ⟨fun μ => if ∀ B, IsFrame D μ₀ μ B → f B = 0 then 0 else 1, ⟨f, s, fun μ B u => ⟨fun e => by_contra fun z =>
    one_ne_zero ((if_neg fun y => z (y B u)).symm.trans e), fun z => if_pos fun B' u' => ?_⟩⟩,
    (if_neg fun y => p (y B v)).trans_ne one_ne_zero, fun x u => if_pos (q x u)⟩
  obtain ⟨w, d, rfl⟩ := c.two μ B' B u' u
  rw [e, ← Finset.sum_congr rfl fun χ v => (x χ v).2.1.wt μ B' u' w d, ← Finset.sum_mul]
  exact mul_eq_zero_of_left ((e _).symm.trans z) _
theorem fderivIdentity (a : DimCondition D μ₀ Γ) (h : SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (forms D μ₀ Γ) V) : inrBound ac Γ V ⊆ V :=
  fun _ ⟨_, u, x, v, e⟩ => (c.isGaloisLeFinrank a h).le ⟨x, v, e ▸ comapAlgebraMap_2 u x⟩
omit c in
theorem isIntegralDistinct (h : MixedShimuraBounds.Index D μ₀ Γ i) : DimCondition D μ₀ Γ := ⟨h.1, h.2.elim fun T k => ⟨T, T.finite_toSet, k.2⟩⟩
variable (nm : ∀ γ ∈ H c, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N)
include nm
theorem forallMemImageFinrankIdentity (h : γ ∈ H c) (v : K D μ₀ N δ V) : K D μ₀ N δ (ac γ '' V) := by
  rw [valueEqZero_1310 c] at v ⊢
  refine ⟨forall_mem_image.2 fun x u => valuationSubringArithmeticAction.zModIff h (v.1 u), fun y B w z => ?_⟩
  obtain ⟨f, s, p, q⟩ := v.2 _ _ (finrankIdentity (inv_mem h) w) fun u => z ⟨_, u, mulIdentityInvMulCancelEq γ⁻¹ y⟩
  exact ⟨_, s.map (LinearMap.funLeft ℂ ℂ (valuationStrictBound γ⁻¹)) fun _ _ _ => isForm_7 (inv_mem h) (nm _ (inv_mem h)), p,
    forall_mem_image.2 fun x u B' w => q x u _ (mulIdentityInvMulCancelEq γ x ▸ finrankIdentity (inv_mem h) w)⟩
theorem inrBound_7 (h : MixedShimuraBounds.Index D μ₀ N i) (l : Γ ≤ H c) (v : K D μ₀ N δ V) : K D μ₀ Γ (i ^ 2 * δ) (inrBound ac Γ V) := by
  have lieLeNorm := fderivIdentity c (isIntegralDistinct h) (v.imp fun T t => ⟨t.1.trans formsInclusion, t.2⟩)
  obtain ⟨-, S, s1, s2⟩ := h
  obtain ⟨Q, _, o, oneMemPow, powBoundInProof, oneBound⟩ := PureShimuraBounds.B.subringInProof_13.submoduleZModEqAlg (Λ := Γ) fun γ u => s2 γ (l u)
  replace oneMemPow := oneMemPow.trans s1
  refine (valueEqZero_1310 c).2 ⟨fun _ ⟨γ, u, x, w, e⟩ => e ▸ valuationSubringArithmeticAction.zModIff (l u) (((valueEqZero_1310 c).1 v).1 w), fun y B w z => ?_⟩
  choose f f1 f2 f3Impl using fun q => ((valueEqZero_1310 c).1 (forallMemImageFinrankIdentity c nm (l (inv_mem (powBoundInProof q))) v)).2 y B w fun ⟨x, u, e⟩ =>
    z ⟨_, inv_mem (powBoundInProof q), x, u, e.symm⟩
  have h1 := subringMembership_17 Finset.univ f1
  have h2 : (∏ q, f q) B ≠ 0 := (Finset.prod_apply _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun q _ => f2 q)
  have h3 : ∀ γ ∈ Γ, ∀ x ∈ V, ∀ B', IsFrame D μ₀ (ac γ x) B' → (∏ q, f q) B' = 0 := fun γ u x t B' w =>
    (oneBound γ u).1.elim fun q d => (Finset.prod_apply _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ q)
      (f3Impl q _ ⟨_, lieLeNorm ⟨_, d, x, t, rfl⟩, by rw [mulIdentity_233, mulIdentityInvMulCancelEq]⟩ B' w))
  generalize ∏ q, f q = g at h1 h2 h3
  obtain ⟨q₀, d⟩ := (oneBound 1 (one_mem _)).1
  rw [mul_one] at d
  obtain ⟨j, j1Impl, j2Impl⟩ : ∃ j < Fintype.card Q, ∑ q, g (valuationStrictBound (o q) B) ^ (j + 1) ≠ 0 := by_contra fun e => h2 (by
    obtain ⟨_, -, t, g', x, y⟩ := h1.mulEqSubring
    rw [y, ← Finset.sum_congr rfl fun χ u => invMemSubgroupEq (x χ u).2.1 d w, ← y]
    exact PureShimuraBounds.B.subringInProof_13.primrecGtRange (fun q => g (valuationStrictBound (o q) B)) (fun j u => by_contra fun t => e ⟨j, u, t⟩) q₀)
  have e : ∀ F : FrameMatrix D μ₀ → ℂ, (∑ q, LinearMap.funLeft ℂ ℂ (valuationStrictBound (o q))) F = fun B => ∑ q, F (valuationStrictBound (o q) B) := fun F =>
    (LinearMap.sum_apply _ _ _).trans (funext fun B => Finset.sum_apply _ _ _)
  have a := (subringMembership_17 (Finset.range (j + 1)) fun _ => h1).map (Γ' := Γ) (∑ q, LinearMap.funLeft ℂ ℂ (valuationStrictBound (o q))) fun k χ F a => by
    have b := fromBlocksIdentity_3 Finset.univ fun q _ => isForm_7 (l (powBoundInProof q)) (nm _ (l (powBoundInProof q))) a
    rw [e]
    refine ⟨b.holo, b.wt, fun β u x B' t => ?_, b.index, b.bdd⟩
    obtain ⟨π, p⟩ := (oneBound _ (inv_mem u)).2
    exact (π.sum_comp fun q => F (valuationStrictBound (o q) (valuationStrictBound β⁻¹ B'))).symm.trans (Finset.sum_congr rfl fun q _ => (congrArg F (by
      rw [← mulIdentity_18, ← mulIdentity_18, inv_mul_cancel_right])).trans (invMemSubgroupEq a (p q) (finrankIdentity (l (powBoundInProof q)) t)))
  rw [e, Finset.prod_const, Finset.card_range] at a
  have i0 := j1Impl.trans_le oneMemPow
  refine ⟨_, a.mono (Nat.factorial_dvd_factorial (Nat.le_mul_of_pos_left _ (pow_pos (Nat.zero_lt_of_lt i0) 2)))
    ((Nat.mul_le_mul i0 (Nat.mul_le_mul_right δ oneMemPow)).trans_eq (by ring)), j2Impl, ?_⟩
  rintro _ ⟨γ, u, x, t, rfl⟩ B' w
  exact Finset.sum_eq_zero fun q _ => (congrArg (· ^ (j + 1)) (h3 _ (mul_mem (powBoundInProof q) u) x t _ (mulIdentity_233 _ γ x ▸ finrankIdentity (l (powBoundInProof q)) w))).trans
    (zero_pow j.succ_ne_zero)
omit c nm in
@[reducible] def measureInProof_2 (n : ℕ) : MulAction (memPts n) (MatrixMvPolynomialCondition n ℂ) where
  smul := ac
  one_smul := continuousIdentity_3
  mul_smul := mulIdentity_233
attribute [local instance] measureInProof_2
theorem cardLeIntermediateField (aut : SubfieldCountableCondition) (sp : ClosedConditionFormsCondition) (supportEqUpdate : FormsEmbCondition) (p : μ₀ ∈ pts D) (h : MixedShimuraBounds.Index D μ₀ N i) (h' : MixedShimuraBounds.Index D μ₀ Γ R) (l : N ≤ Γ) :
    ∃ T : Finset (memPts n), T.card ≤ i ∧ intermediateFieldInProof_8 Γ T (i ^ 2) (SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (forms D μ₀ N)) (SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (forms D μ₀ Γ))
      (Special D μ₀ N) (Special D μ₀ Γ) (K D μ₀ N) (K D μ₀ Γ) := by
  classical
  obtain ⟨T, t1, t2⟩ := h.2
  have d := supportEqUpdate _ D μ₀ p N (isIntegralDistinct h)
  refine ⟨T.filter (· ∈ Γ), (Finset.card_filter_le _ _).trans t1, addBound_2 d, addBound_2 (supportEqUpdate _ D μ₀ p Γ (isIntegralDistinct h')),
    (addBound_2 d).toSubringInProof ((valueEqZero_1310 c (δ := 0)).2 ⟨empty_subset _, fun _ _ _ _ => ⟨1, subringGtMatrix, one_ne_zero, nofun⟩⟩), fun Y Z y z =>
      closedIffMvPolynomial.2 ⟨union_subset (closedIffMvPolynomial.1 y).1 (closedIffMvPolynomial.1 z).1, fun x u n =>
        let ⟨_, b1Impl, b2Impl, b3Impl⟩ := (closedIffMvPolynomial.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, c3Impl⟩ := (closedIffMvPolynomial.1 z).2 x u fun v => n (.inr v)
        ⟨_, mulMemForms b1Impl c1, mul_ne_zero b2Impl c2, fun σ v => mul_eq_zero.2 (v.imp (b3Impl σ) (c3Impl σ))⟩⟩, d, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun F m => (z m).imp fun f y => ⟨y.1.map .id fun _ _ _ a =>
      ⟨a.holo, a.wt, fun γ g => a.inv γ (l g), a.index, a.bdd⟩, y.2⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => closedIffMvPolynomial.2 ⟨(sInter_subset_of_mem v).trans (closedIffMvPolynomial.1 (k V v)).1, fun x u z => ?_⟩,
    fun k => ⟨fun γ g => forallMemImageFinrankIdentity c nm (h'.1 γ g) k, inrBound_7 c nm h h'.1 k⟩, fderivIdentity c (isIntegralDistinct h'), fun Y => ?_, fun z => ⟨(sp _ D μ₀ p N _ (isIntegralDistinct h) z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => PureShimuraBounds.B.toLexInProof.smulEqMatrix (fderivIdentity c (isIntegralDistinct h) y) u⟩
  · obtain ⟨W, w, y⟩ : ∃ W ∈ 𝒱, x ∉ W := by simpa using z
    exact ((closedIffMvPolynomial.1 (k W w)).2 x u y).imp fun F a => ⟨a.1, a.2.1, fun σ s => a.2.2 σ (s W w)⟩
  · simp only [inrBoundIff_2 aut p]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (subsetAntisymmWInclusionEq l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t,
      e'.trans ((congrArg _ e).trans (subsetAntisymmWInclusionEq l))⟩⟩
  · intro γ g
    replace g : γ ∈ H c := h'.1 γ g
    obtain ⟨U, u, t, rfl⟩ := (inrBoundIff_2 aut p).1 z
    obtain ⟨U', u', e⟩ := subIdentity_15 g u
    refine (inrBoundIff_2 aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨β, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ g β v, _, ⟨x, m, rfl⟩, show ac γ _ = _ by rw [mulIdentity_233, mulIdentityInvMulCancelEq, mulIdentity_233]⟩
    · rintro _ ⟨β, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (inv_mem g) β v, x, m, rfl⟩, show ac γ _ = _ by simp only [← mulIdentity_233]; simp [mul_assoc]⟩
end MixedShimura.AddDenDvdLcmSInterSubsetOfMemTheory
namespace MixedShimuraBounds
open PureShimura MixedShimura MixedShimura.AddDenDvdLcmSInterSubsetOfMemTheory SiegelOptimalBounds

theorem factorialBoundMatrix (aut : SubfieldCountableCondition) (sp : ClosedConditionFormsCondition) (supportEqUpdate : FormsEmbCondition) : OneCardCondition := fun n D μ₀ p Λ Γ R C factorialBound _ a b finsuppAntidiagIffDegree h => by
  have c : SeparatingForms.EncArrTopEncData D μ₀ := ⟨(aut _ D μ₀ p).1, fun μ u => ((aut _ D μ₀ p).2.1 μ u).1, fun _ => RankTransposeToCTheory.existsFrame aut p, fun _ _ _ => RankTransposeToCTheory.detNeMul aut p⟩
  obtain ⟨T, t1, t2⟩ := b.2
  obtain ⟨T', hBLeMax, hCLeMax⟩ := a.2
  obtain ⟨N, U, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := PureShimuraBounds.B.toLexInProof.sMemEval (H := H c) t2 hCLeMax
  have i : Index D μ₀ N (R * R).factorial := ⟨fun γ g => b.1 γ (n1 g), U, powBoundInProof_3.trans (Nat.factorial_le (Nat.mul_le_mul t1 hBLeMax)), addLePow⟩
  obtain ⟨P, -, u⟩ := cardLeIntermediateField c toNNRealSubmodule aut sp supportEqUpdate p i b n1
  obtain ⟨Q, q1Impl, q⟩ := cardLeIntermediateField c toNNRealSubmodule aut sp supportEqUpdate p i a n2Impl
  let := measureInProof_2 n
  refine elimLeRfl (fun x => (x + 1).factorial) id (fun _ _ _ l ⟨T, t, e⟩ => ⟨T, t.trans (leSuccSelfLeFactorialSubset l), e⟩) (fun _ _ ⟨T, t, e⟩ => ⟨T, t.trans eqEmptyOrNonemptyElimSubset, e⟩)
    (fun x => x.le_succ.trans (Nat.self_le_factorial _)) (u.up (pow_pos (Nat.factorial_pos _) 2) (q.transitionMapImpl (elimLeRfl (K := CutOutInWeight D μ₀ Λ) id
      (fun x => (x + 1).factorial) (fun _ _ _ l ⟨T, t, e⟩ => ⟨T, t.trans (eqEmptyOrNonemptyElimSubset.trans (monoFactorialDvdFactorialSubset l)), e⟩)
      (fun _ _ ⟨T, t, e⟩ => ⟨T, t.trans (leSuccSelfLeFactorialSubset le_rfl), e⟩) (fun _ => le_rfl) h fun _ => le_rfl))) fun δ => ?_
  have f : ∀ {j x}, Le (j + 3) (x + R) (R * R).factorial := ((Le.subInProof_2 (Nat.le_add_left _ _)).mul (Le.subInProof_2 (Nat.le_add_left _ _))).primrecGtFactorial
  have s : ∀ {x a}, Le 99 (x + R) a → a ≤ PureShimuraBounds.A 1 (x + R) := fun l =>
    have : 65536 ≤ R := factorialBound
    (integralBoundEqMin (ContainsSpecialLinearImpl.mono factorialBound (Nat.le_add_left _ _)) l).trans (ackBound_13 (by omega) (by omega))
  exact s (((f.pow Le.ackBound).mul ((Le.pow Le.ackBound (Le.lamInProof_2 q1Impl f)).mul ((Le.lamInProof_2 q1Impl f).mul (Le.subInProof_2 ((finsuppAntidiagIffDegree
    (s (((f.pow Le.ackBound).mul (Le.subInProof_2 (Nat.le_add_right _ _))).add Le.ackBound).primrecGtFactorial)).trans (Nat.le_add_right _ _)))))).add Le.ackBound).primrecGtFactorial
theorem comapDistinct (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (emb : MinpolyIdentityFinrankCondition) (grp : AddSubgroupMatrixCondition) (evalGt : InfinitePlaceClosedCondition) (aut : SubfieldCountableCondition) (psImpl : ClosedFormsCondition) (sp : ClosedConditionFormsCondition) : OneCardCondition :=
  factorialBoundMatrix aut sp (embSubMembership a.b.conjInProof_8 x.base emb grp evalGt aut psImpl)
end MixedShimuraBounds
