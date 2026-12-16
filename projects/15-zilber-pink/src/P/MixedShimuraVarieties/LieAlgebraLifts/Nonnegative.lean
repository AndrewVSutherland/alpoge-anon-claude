import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.MixedShimuraVarieties.MixedSiegelBounds.DistLeAddSpec

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimura.L
open Matrix Module PureShimura PureShimura.L
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
open AdelicGaloisAction (degreeOfEqMinpoly fromBlocksIdentity)
variable {D D' E : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}

section
variable {α β : Type} {x : MatrixMvPolynomialCondition D.n α} {x' : MatrixMvPolynomialCondition D'.n α}
theorem elimIdentity_16 (a) : degreeOfEqMinpoly e x x' (e a) = Sum.elim x x' a := by simp only [degreeOfEqMinpoly, Function.comp_apply, Equiv.symm_apply_apply]
theorem inlIdentity_8 (a) : degreeOfEqMinpoly e x x' (e (.inl a)) = x a := elimIdentity_16 _
theorem inrIdentity_3 (a) : degreeOfEqMinpoly e x x' (e (.inr a)) = x' a := elimIdentity_16 _
variable (e) in
theorem uIdentity_2 (u : MatrixMvPolynomialCondition E.n α) : ∃ x x', u = degreeOfEqMinpoly e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), funext fun i => by
    obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [inlIdentity_8, inrIdentity_3]⟩
theorem letIToAlgebraGt (f : α → β) : f ∘ degreeOfEqMinpoly e x x' = degreeOfEqMinpoly e (f ∘ x) (f ∘ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Function.comp_apply, inlIdentity_8, inrIdentity_3]
theorem pairPrimrecRelGt (P : α → Prop) : (∀ i, P (degreeOfEqMinpoly e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  e.surjective.forall.trans (by simp only [Sum.forall, inlIdentity_8, inrIdentity_3])
end
section
variable {R : Type} [CommRing R] {x : MatrixMvPolynomialCondition D.n R} {x' : MatrixMvPolynomialCondition D'.n R} {A : FlipCondition D.n R} {B : FlipCondition D'.n R}
theorem iffFunextIffAndCongr : degreeOfEqMinpoly e x x' = 0 ↔ x = 0 ∧ x' = 0 :=
  funext_iff.trans ((pairPrimrecRelGt (· = 0)).trans (and_congr funext_iff funext_iff).symm)
theorem fromBlocksIdentity_6 (a b) : fromBlocksIdentity e A B (e a) (e b) = fromBlocks A 0 0 B a b := by
  simp only [fromBlocksIdentity, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem surjectiveMulVecEq : fromBlocksIdentity e A B *ᵥ degreeOfEqMinpoly e x x' = degreeOfEqMinpoly e (A *ᵥ x) (B *ᵥ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, inlIdentity_8, inrIdentity_3, fromBlocksIdentity_6, Fintype.sum_sum_type] <;> simp
end
end

section
variable {D D' : Dt} {f : Fin D'.n → Fin D.n} {U U' : CoeffConstantZeroCondition D.n} {V : CoeffConstantZeroCondition D'.n} {y y' y'' w : MatrixMvPolynomialCondition D.n ℝ}
def toLexInProof (D D' : Dt) (f : Fin D'.n → Fin D.n) : Prop :=
  ∀ (R : Type) [CommRing R] (a b : MatrixMvPolynomialCondition D.n R), (ad D.L R a *ᵥ b) ∘ f = ad D'.L R (a ∘ f) *ᵥ (b ∘ f)
def bkImpl {n n' : ℕ} (f : Fin n' → Fin n) (V : CoeffConstantZeroCondition n') : CoeffConstantZeroCondition n := V.comap (LinearMap.funLeft ℚ ℚ f)
theorem submoduleIff_17 : w ∈ submoduleInProof_2 (bkImpl f V) ↔ w ∘ f ∈ submoduleInProof_2 V := by
  simp only [toRMemSubmodule]; rfl
theorem toLexInProof.intermediateFieldGt (h : toLexInProof D D' f) (s : D'.Sub V) : D.Sub (bkImpl f V) := fun a u b v => by
  show (ad D.L ℚ a *ᵥ b) ∘ f ∈ V
  rw [h]; exact s _ u _ v
theorem toLexInProof.inlEqMvPolynomial (h : toLexInProof D D' f) (hy : y ∈ D.X) (s : D'.SubSubmoduleCondition V (y ∘ f)) : D.SubSubmoduleCondition (bkImpl f V) y :=
  ⟨hy, h.intermediateFieldGt s.2.1, fun a u => submoduleIff_17.2 (by rw [h]; exact s.2.2 _ u)⟩
theorem toLexInProof.pp (h : toLexInProof D D' f) (u : w ∈ D.pp y) : w ∘ f ∈ D'.pp (y ∘ f) := by
  obtain ⟨z, rfl⟩ := u
  exact ⟨z ∘ f, (h ℝ y z).symm⟩
theorem toLexInProof.subDep (h : toLexInProof D D' f) (hy : y ∘ f ∈ D'.X) : D.subDep y ≤ bkImpl f (D'.subDep (y ∘ f)) :=
  sInf_le ⟨h.intermediateFieldGt (subDep_2 hy).2.1, submoduleIff_17.2 (subDep_2 hy).2.2⟩
theorem minpolyIdentityLeFinrank (h : ∀ w ∈ submoduleInProof_2 U, w ∈ D.pp y → w ∈ submoduleInProof_2 U') : D.minpolyIdentity U y ≤ D.minpolyIdentity U' y :=
  Nat.div_le_div_right (Submodule.finrank_mono fun w u => ⟨h w u.1 u.2, u.2⟩)
theorem minpolyIdentityBound (h : U ≤ U') : D.minpolyIdentity U y ≤ D.minpolyIdentity U' y := minpolyIdentityLeFinrank fun _ u _ => submoduleIff_2.2 h u
theorem xEqZero_3 {n : ℕ} : submoduleInProof_2 (⊥ : CoeffConstantZeroCondition n) = ⊥ := le_bot_iff.1 (submoduleIff.2 fun x u => by
  rw [(Submodule.mem_bot _).1 u]; exact funext fun _ => Rat.cast_zero)
theorem minpolyIdentityEqZero : D.minpolyIdentity ⊥ y = 0 := by rw [Dt.minpolyIdentity, xEqZero_3, bot_inf_eq, finrank_bot]
theorem submoduleMemBot (h : y ∈ D.X) : D.SubSubmoduleCondition ⊥ y := ⟨h, fun x _ z u => by rw [(Submodule.mem_bot _).1 u, mulVec_zero]; exact zero_mem _,
  fun x u => by rw [(Submodule.mem_bot _).1 (xEqZero_3.le (submoduleMembership u)), mulVec_zero]; exact zero_mem _⟩
theorem minpolyIdentityEqZero_2 (h : ∀ w ∈ submoduleInProof_2 U, w ∈ D.pp y → w = 0) : D.minpolyIdentity U y = 0 :=
  Nat.le_zero.1 ((minpolyIdentityLeFinrank fun w u v => by rw [h w u v]; exact zero_mem _).trans minpolyIdentityEqZero.le)
theorem wMemSubmodule_6 (h : D.SubSubmoduleCondition U y) (h' : D.SubSubmoduleCondition U' y) (s : U ≤ U') (m : D.minpolyIdentity U' y ≤ D.minpolyIdentity U y) (u : w ∈ submoduleInProof_2 U') (v : w ∈ D.pp y) : w ∈ submoduleInProof_2 U :=
  ((Submodule.eq_of_le_of_finrank_le (inf_le_inf_right (D.pp y) (submoduleIff_2.2 s)) (by rw [finrankEqMinpolyIdentity h, finrankEqMinpolyIdentity h']; omega)).ge ⟨u, v⟩).1
theorem submoduleSubmoduleInclusion (h : U ≤ U') : D.submoduleSubmodule U y ⊆ D.submoduleSubmodule U' y := fun _ u => ⟨u.1, submoduleIff_2.2 h u.2⟩
theorem yMemSubmoduleSubmodule_4 (h : y ∈ D.X) (u : y' ∈ D.submoduleSubmodule U y) : y ∈ D.submoduleSubmodule U y' := ⟨h, by simpa using neg_mem u.2⟩

theorem minpolyIdentityIdentity_6 (x : LieCanonicalHeightsAddBoundGraphData) (h : D.SubSubmoduleCondition U y) (u : y' ∈ D.submoduleSubmodule U y) :
    D.sd y' + D.minpolyIdentity (U ⊓ D.subDep y) y = D.sd y + D.minpolyIdentity (U ⊓ D.subDep y') y' := by
  obtain ⟨h', m⟩ := (x.dimInProof_3 D U y h).1 y' u
  have k : ∀ z, D.SubSubmoduleCondition U z → D.IntegralIdentityLogCondition (U ⊔ D.subDep z) z ∧ D.minpolyIdentity (U ⊔ D.subDep z) z + D.minpolyIdentity (U ⊓ D.subDep z) z = D.sd z + D.minpolyIdentity U z := fun z hz => by
    obtain ⟨a, b⟩ := (x.dimInProof_5 D U z).2 hz
    refine ⟨a, ?_⟩
    rw [← b, ← (x.addBound_3 D _ z (submoduleIdentityMulVecLinApply hz (submoduleSpanInduction (subDep_2 hz.1)))).2.2.2.2.2.2.1, Dt.slice, integralBoundIdentity, inf_inf_distrib_right]
    rfl
  have s : ∀ z z', D.SubSubmoduleCondition U z → z' ∈ D.submoduleSubmodule U z → U ⊔ D.subDep z' ≤ U ⊔ D.subDep z := fun z z' a b => sup_le le_sup_left
    (sInf_le ⟨(k z a).1.2.1, by simpa using add_mem (submoduleIff_2.2 le_sup_left b.2) (k z a).1.2.2⟩)
  have e := le_antisymm (s _ _ h u) (s _ _ h' (yMemSubmoduleSubmodule_4 h.1 u))
  have e' := ((x.dimInProof_3 D _ y (submoduleSpanInduction (k y h).1)).1 y' (submoduleSubmoduleInclusion le_sup_left u)).2
  have k1Impl := (k y h).2
  have k2Impl := (k y' h').2
  rw [e] at k2Impl
  omega
theorem linearMapEqZero_3 {t} (h : y ∈ D.X) (p : AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData D U t y) : D.IntegralIdentityLogCondition (LinearMap.ker (ad D.L ℚ (zeroLocusGt t)).mulVecLin) y ∧
    D.minpolyIdentity (U ⊓ LinearMap.ker (ad D.L ℚ (zeroLocusGt t)).mulVecLin) y = 0 := by
  refine ⟨⟨h, fun a u b v => ?_, toRMemSubmodule.2 fun φ => ?_⟩, minpolyIdentityEqZero_2 fun w u v => ?_⟩
  · have u' : ad D.L ℚ (zeroLocusGt t) *ᵥ a = 0 := u
    have v' : ad D.L ℚ (zeroLocusGt t) *ᵥ b = 0 := v
    have := congrArg (· *ᵥ b) (mulIdentity_3 (L := D.L) (zeroLocusGt t) a)
    simp only [u', valueEqZero, zero_mulVec, sub_mulVec, ← mulVec_mulVec, v', mulVec_zero, sub_zero] at this
    exact this.symm
  · show ad D.L ℚ (zeroLocusGt t) *ᵥ _ = 0
    rw [mulVecDotProductEq, ← matrixIdentityMapNegEq, show ad D.L ℝ y *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = 0 from p.2 _ p.1 (valueEqZero_5 _), neg_eq_zero]
    exact funext fun _ => φ.map_zero
  · have : ad D.L ℝ y *ᵥ w = 0 := wMembership (W := ⊥) (U := U ⊓ _) (fun a s => p.2 a s.1 (by rw [mulVecDotProductEq, neg_eq_zero]; exact s.2)) w u
    rw [← neg_eq_zero, ← mulVecLinApplyMulVecMulVecEq h v, this, mulVec_zero]
theorem minpolyIdentityEqZero_3 {t} (h : y ∈ D.X) (p : AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData D U t y) : D.minpolyIdentity (U ⊓ D.subDep y) y = 0 :=
  Nat.le_zero.1 ((minpolyIdentityBound (inf_le_inf_left _ (sInf_le (linearMapEqZero_3 h p).1.2))).trans (linearMapEqZero_3 h p).2.le)
theorem yIdentity_69 (x : LieCanonicalHeightsAddBoundGraphData) {t} (h : D.SubSubmoduleCondition U y) (u : y' ∈ D.submoduleSubmodule U y) (p : AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData D U t y) (p' : AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData D U t y') : y' = y := by
  obtain ⟨a, m⟩ := linearMapEqZero_3 h.1 p
  have := ((x.dimInProof_3 D ⊥ y (submoduleMemBot h.1)).2.1 _ (submoduleIdentityMulVecLinApply h (submoduleSpanInduction a)) (submoduleSubmoduleInclusion bot_le)).2 (m.trans minpolyIdentityEqZero.symm).le
  exact sub_eq_zero.1 (xEqZero_3.le (this.ge ⟨u.1, submoduleIdentity_4.ge ⟨u.2, sub_mem (linearMapEqZero_3 u.1 p').1.2.2 a.2.2⟩⟩).2)
theorem minpolyIdentityIdentity_14 {s : Fin D.n → Fin D'.n} (h : toLexInProof D D' f) (h' : toLexInProof D' D s) (e : ∀ i, f (s i) = i) (hy : y ∈ D.X) (hy' : y ∘ f ∈ D'.X) :
    D'.minpolyIdentity (V ⊓ D'.subDep (y ∘ f)) (y ∘ f) = D.minpolyIdentity (bkImpl f V ⊓ D.subDep y) y := by
  have c : ∀ {R : Type} (a : MatrixMvPolynomialCondition D.n R), (a ∘ f) ∘ s = a := fun a => funext fun i => congrArg a (e i)
  have m : D'.subDep (y ∘ f) ≤ LinearMap.eqLocus (LinearMap.funLeft ℚ ℚ (s ∘ f)) LinearMap.id := sInf_le ⟨fun a u b v => by
    have u' : (a ∘ s) ∘ f = a := u
    have v' : (b ∘ s) ∘ f = b := v
    show ((ad D'.L ℚ a *ᵥ b) ∘ s) ∘ f = ad D'.L ℚ a *ᵥ b
    rw [h', h, u', v'], toRMemSubmodule.2 fun φ => congrArg (· ∘ f) (c (φ ∘ y))⟩
  have m' : submoduleInProof_2 (D'.subDep (y ∘ f)) ≤ LinearMap.eqLocus (LinearMap.funLeft ℝ ℝ (s ∘ f)) LinearMap.id :=
    submoduleIff.2 fun a u => congrArg isAdicCompleteIdeal (m u)
  have k : (submoduleInProof_2 (bkImpl f V ⊓ D.subDep y) ⊓ D.pp y).map (LinearMap.funLeft ℝ ℝ f) = submoduleInProof_2 (V ⊓ D'.subDep (y ∘ f)) ⊓ D'.pp (y ∘ f) := by
    rw [submoduleIdentity_4, submoduleIdentity_4]
    refine le_antisymm ?_ fun w ⟨⟨u, v⟩, p⟩ => ?_
    · rintro _ ⟨w, ⟨⟨u, v⟩, p⟩, rfl⟩
      exact ⟨⟨(submoduleIff_17 (f := f)).1 u, (submoduleIff_17 (f := f)).1 (submoduleIff_2.2 (h.subDep hy') v)⟩, h.pp p⟩
    · have q : (w ∘ s) ∘ f = w := m' v
      have v' := submoduleIff_17.1 (submoduleIff_2.2 (h'.subDep (by rwa [c])) v)
      have p' := h'.pp p
      rw [c] at v' p'
      exact ⟨w ∘ s, ⟨⟨submoduleIff_17.2 (by rwa [q]), v'⟩, p'⟩, q⟩
  rw [Dt.minpolyIdentity, Dt.minpolyIdentity, ← k, ← (Submodule.equivMapOfInjective _ (fun a b u => by
    rw [← c a, ← c b]; exact congrArg (· ∘ s) u) _).finrank_eq]
variable {E : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem inlEqA {R : Type} (a : MatrixMvPolynomialCondition D.n R) (b : MatrixMvPolynomialCondition D'.n R) : AdelicGaloisAction.degreeOfEqMinpoly e a b ∘ (e ∘ .inl) = a := funext inlIdentity_8
theorem inrEqB {R : Type} (a : MatrixMvPolynomialCondition D.n R) (b : MatrixMvPolynomialCondition D'.n R) : AdelicGaloisAction.degreeOfEqMinpoly e a b ∘ (e ∘ .inr) = b := funext inrIdentity_3
theorem inlInProof_17 (h : AdelicGaloisAction.SubgroupZModCondition_2 e) : toLexInProof E D (e ∘ .inl) := fun R _ a b => by
  obtain ⟨a, a', rfl⟩ := uIdentity_2 e a
  obtain ⟨b, b', rfl⟩ := uIdentity_2 e b
  rw [h.1, surjectiveMulVecEq, inlEqA, inlEqA, inlEqA]
theorem inrInProof_5 (h : AdelicGaloisAction.SubgroupZModCondition_2 e) : toLexInProof E D' (e ∘ .inr) := fun R _ a b => by
  obtain ⟨a, a', rfl⟩ := uIdentity_2 e a
  obtain ⟨b, b', rfl⟩ := uIdentity_2 e b
  rw [h.1, surjectiveMulVecEq, inrEqB, inrEqB, inrEqB]
theorem subgroupZMod_85 {f : Fin D.n → Fin D'.n} (h : AdelicGaloisAction.SubgroupZModCondition_2 e) (h' : toLexInProof D' D f) : toLexInProof D' E (AdelicGaloisAction.degreeOfEqMinpoly e f id) := fun R _ a b => by
  rw [letIToAlgebraGt, letIToAlgebraGt, letIToAlgebraGt, h.1, surjectiveMulVecEq, h']; rfl
theorem topIffGam {w : MatrixMvPolynomialCondition E.n ℝ} (a : w ∘ (e ∘ .inl) = 0) (b : w ∘ (e ∘ .inr) = 0) : w = 0 := by
  obtain ⟨u, v, rfl⟩ := uIdentity_2 e w
  exact iffFunextIffAndCongr.2 ⟨(inlEqA u v).symm.trans a, (inrEqB u v).symm.trans b⟩
end
theorem evalNeBall {n a b : ℕ} {W : Submodule ℝ (MatrixMvPolynomialCondition n ℝ)} {W₁ : Submodule ℝ (MatrixMvPolynomialCondition a ℝ)} {W₂ : Submodule ℝ (MatrixMvPolynomialCondition b ℝ)} (f₁ : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition a ℝ)
    (f₂ : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition b ℝ) (h : ∀ w ∈ W, f₁ w ∈ W₁) (h' : ∀ w ∈ W, f₁ w = 0 → f₂ w ∈ W₂ ∧ (f₂ w = 0 → w = 0)) :
    finrank ℝ W ≤ finrank ℝ W₁ + finrank ℝ W₂ := by
  rw [← (f₁.restrict h).finrank_range_add_finrank_ker]
  refine add_le_add (Submodule.finrank_le _) (LinearMap.finrank_le_finrank_of_injective (f := (f₂ ∘ₗ W.subtype ∘ₗ
    (LinearMap.ker (f₁.restrict h)).subtype).codRestrict W₂ fun w => (h' _ w.1.2 (congrArg Subtype.val w.2)).1) ?_)
  exact (injective_iff_map_eq_zero _).2 fun w u => Subtype.ext (Subtype.ext
    ((h' _ w.1.2 (congrArg Subtype.val w.2)).2 (congrArg Subtype.val u)))

section
open SiegelModularVarieties (Pt matrixSymplecticGroup SubringIsHomogeneousOneData MatrixMatrixCondition numberFieldHeight pNeEval castToBlocks)
open OptimalSubvarieties (LowLieCondition coeffMembership analyticAtIdentity valuationBound_7 valuationEqOne_3 subInProof_7 submatrixIdentity_2 rankLeMinpoly detEqUniv detNeAlgebraMap morGt ssImpl submoduleMatrix_6)
variable {g r : ℕ} {A A' : matrixSymplecticGroup (g + r) ℚ} {𝔩 𝔨 : SiegelModularVarieties.Lie (g + r)} {𝔥 : SiegelModularVarieties.Lie g} {T T' : Pt (g + r)} {𝔲 subInProof_188 : OptimalSubvarieties.Sub r}
def nonnegativeInProof (g r : ℕ) : SiegelModularVarieties.Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | LowLieCondition A ∧ coeffMembership A = 0}
def factorialBound (r : ℕ) (𝔥 : SiegelModularVarieties.Lie g) : SiegelModularVarieties.Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | LowLieCondition A ∧ coeffMembership A ∈ 𝔥}
def natDegreeNeEval_2 (𝔩 : SiegelModularVarieties.Lie (g + r)) : SiegelModularVarieties.Lie g := LieSubalgebra.lieSpan ℚ _ (coeffMembership '' (𝔩 : Set (matrixSymplecticGroup (g + r) ℚ)))
theorem lieSubalgebraLieSpanMonoLe (h : 𝔩 ≤ 𝔨) : natDegreeNeEval_2 𝔩 ≤ natDegreeNeEval_2 𝔨 := LieSubalgebra.lieSpan_mono (Set.image_mono h)
theorem nonnegativeIdentity_2 : nonnegativeInProof g r = factorialBound r ⊥ := by simp only [nonnegativeInProof, factorialBound, LieSubalgebra.mem_bot]
theorem minpolyIdentityEqZero_4 (τ : Pt g) : SiegelModularVarieties.minpolyIdentity ⊥ τ = 0 := by
  have : SiegelModularVarieties.submoduleInProof_2 (⊥ : SiegelModularVarieties.Lie g) = ⊥ := Submodule.span_eq_bot.2 (by
    rintro _ ⟨A, u, rfl⟩
    rw [(LieSubalgebra.mem_bot _).1 u]; exact Matrix.map_zero _ Rat.cast_zero)
  rw [SiegelModularVarieties.minpolyIdentity, this, bot_inf_eq, finrank_bot]
variable (a : SubmoduleFrameSubalgebraEmbGraphData)
include a
theorem aevalIff_7 : LowLieCondition A ↔ ∃ c b v S, SubringIsHomogeneousOneData b ∧ S.IsSymm ∧ A = analyticAtIdentity c b v S :=
  ⟨fun ⟨u, c, v⟩ => ⟨-c, ((a.l.extInProof_7 g r).2.1 ℚ A (-c)).1 ⟨u, by simpa using v⟩⟩, fun ⟨c, u⟩ =>
    let k := ((a.l.extInProof_7 g r).2.1 ℚ A c).2 u; ⟨k.1, -c, k.2⟩⟩
theorem coeffMembershipEqB (c : ℚ) b (v : OptimalSubvarieties.subringInProof_9 g r ℚ) S : coeffMembership (analyticAtIdentity c b v S) = b := ((a.l.extInProof_7 g r).1 ℚ c c c b b v v S S).2.2.1
theorem coeffMembership_3 (h : LowLieCondition A) : SubringIsHomogeneousOneData (coeffMembership A) := by
  obtain ⟨c, b, v, S, u, -, rfl⟩ := (aevalIff_7 a).1 h
  rwa [coeffMembershipEqB a]
theorem coeffMembershipIdentity_13 (h : LowLieCondition A) (h' : LowLieCondition A') : coeffMembership ⁅A, A'⁆ = ⁅coeffMembership A, coeffMembership A'⁆ := by
  obtain ⟨c, b, v, S, u, -, rfl⟩ := (aevalIff_7 a).1 h
  obtain ⟨c', b', v', S', u', -, rfl⟩ := (aevalIff_7 a).1 h'
  rw [Ring.lie_def, ((a.l.extInProof_7 g r).1 ℚ c c' c b b' v v' S S').2.2.2.2 u u', coeffMembershipEqB a, coeffMembershipEqB a, coeffMembershipEqB a, Ring.lie_def]
theorem factorialBoundIffCoeffMembership : A ∈ factorialBound r 𝔥 ↔ LowLieCondition A ∧ coeffMembership A ∈ 𝔥 := by
  obtain ⟨𝔭, p, -⟩ := (a.l.extInProof_3 g r).2.1
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  simp only [factorialBound, ← p] at h ⊢
  exact (LieSubalgebra.lieSpan_le (K := ⟨⟨⟨⟨{A | A ∈ 𝔭 ∧ coeffMembership A ∈ 𝔥}, fun u v => ⟨add_mem u.1 v.1, add_mem u.2 v.2⟩⟩,
    zero_mem _, zero_mem 𝔥⟩, fun c _ u => ⟨𝔭.smul_mem c u.1, 𝔥.smul_mem c u.2⟩⟩, fun u v => ⟨𝔭.lie_mem u.1 v.1, by
      rw [coeffMembershipIdentity_13 a ((p _).1 u.1) ((p _).1 v.1)]; exact 𝔥.lie_mem u.2 v.2⟩⟩)).2 subset_rfl h
theorem nonnegativeIffMatrixDim : A ∈ nonnegativeInProof g r ↔ LowLieCondition A ∧ coeffMembership A = 0 := by rw [nonnegativeIdentity_2, factorialBoundIffCoeffMembership a, LieSubalgebra.mem_bot]
theorem mulIff_16 (p : ∀ A ∈ 𝔩, LowLieCondition A) {b} : b ∈ natDegreeNeEval_2 𝔩 ↔ ∃ A ∈ 𝔩, coeffMembership A = b := by
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  exact (LieSubalgebra.lieSpan_le (K := ⟨⟨⟨⟨coeffMembership '' (𝔩 : Set (matrixSymplecticGroup (g + r) ℚ)), by
    rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩; exact ⟨A + B, add_mem u v, rfl⟩⟩, 0, zero_mem _, rfl⟩, by
    rintro c _ ⟨A, u, rfl⟩; exact ⟨c • A, 𝔩.smul_mem c u, rfl⟩⟩, by
    rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩; exact ⟨⁅A, B⁆, 𝔩.lie_mem u v, coeffMembershipIdentity_13 a (p _ u) (p _ v)⟩⟩)).2 subset_rfl h
theorem mulIffCoeffMembership (p : ∀ A ∈ 𝔩, LowLieCondition A) : MatrixMatrixCondition (natDegreeNeEval_2 𝔩) := fun b h => by
  obtain ⟨A, u, rfl⟩ := (mulIff_16 a p).1 h
  exact coeffMembership_3 a (p A u)
theorem nonnegativeLeCard : nonnegativeInProof g r ≤ factorialBound r 𝔥 := fun _ h => (factorialBoundIffCoeffMembership a).2 ⟨((nonnegativeIffMatrixDim a).1 h).1, ((nonnegativeIffMatrixDim a).1 h).2 ▸ zero_mem _⟩
theorem subLeFactorialBound (p : ∀ A ∈ 𝔩, LowLieCondition A) : 𝔩 ≤ factorialBound r (natDegreeNeEval_2 𝔩) := fun A h => (factorialBoundIffCoeffMembership a).2 ⟨p A h, (mulIff_16 a p).2 ⟨A, h, rfl⟩⟩
theorem nonnegativeEqFactorialBound (p : ∀ A ∈ 𝔩, LowLieCondition A) : nonnegativeInProof g r ⊔ 𝔩 = factorialBound r (natDegreeNeEval_2 𝔩) := le_antisymm (sup_le (nonnegativeLeCard a) (subLeFactorialBound a p)) fun A h => by
  obtain ⟨B, u, e⟩ := (mulIff_16 a p).1 ((factorialBoundIffCoeffMembership a).1 h).2
  rw [← sub_add_cancel A B]
  exact add_mem (le_sup_left (α := SiegelModularVarieties.Lie (g + r)) ((nonnegativeIffMatrixDim a).2 ⟨((factorialBoundIffCoeffMembership a).1 (sub_mem h (subLeFactorialBound a p u))).1, sub_eq_zero.2 e.symm⟩))
    (le_sup_right (α := SiegelModularVarieties.Lie (g + r)) u)
theorem aMemNonnegative (h : LowLieCondition A) : A ∈ (nonnegativeInProof g r).normalizer := (LieSubalgebra.mem_normalizer_iff _ _).2 fun B u => by
  obtain ⟨u, v⟩ := (nonnegativeIffMatrixDim a).1 u
  refine (nonnegativeIffMatrixDim a).2 ⟨((factorialBoundIffCoeffMembership a (𝔥 := ⊤)).1 (LieSubalgebra.lie_mem _ ((factorialBoundIffCoeffMembership a).2 ⟨h, trivial⟩) ((factorialBoundIffCoeffMembership a).2 ⟨u, trivial⟩))).1, ?_⟩
  rw [coeffMembershipIdentity_13 a h u, v, lie_zero]
theorem nonnegativeInProof_2 (h : T ∈ detEqUniv g r) : OptimalSubvarieties.SubSubmoduleCondition (nonnegativeInProof g r) T :=
  let k := (a.l.extInProof_3 g r).2.2 T h
  (k.2.2.2.1 _ fun _ u => ((nonnegativeIffMatrixDim a).1 u).1).2 fun A u => aMemNonnegative a (k.1.2.1 A u)
theorem nonnegativeMembership : submatrixIdentity_2 g r ∈ nonnegativeInProof g r :=
  (nonnegativeIffMatrixDim a).2 ⟨(aevalIff_7 a).2 ⟨1, 0, 0, 0, by simp [SubringIsHomogeneousOneData], isSymm_zero, rfl⟩, coeffMembershipEqB a _ _ _ _⟩
theorem nonnegativeIdentity_3 (p : ∀ A ∈ 𝔩, LowLieCondition A) : valuationEqOne_3 (𝔩 ⊓ nonnegativeInProof g r) = valuationEqOne_3 𝔩 ∧ subInProof_7 (𝔩 ⊓ nonnegativeInProof g r) = subInProof_7 𝔩 := by
  have : ∀ v S, analyticAtIdentity 0 0 v S ∈ 𝔩 ⊓ nonnegativeInProof g r ↔ analyticAtIdentity 0 0 v S ∈ 𝔩 := fun v S => ⟨fun u => u.1, fun u => ⟨u, (nonnegativeIffMatrixDim a).2 ⟨p _ u, coeffMembershipEqB a _ _ _ _⟩⟩⟩
  simp only [valuationEqOne_3, subInProof_7, this, and_self]
theorem valuationBoundBound_12 : valuationBound_7 𝔩 ≤ natDegreeNeEval_2 𝔩 := LieSubalgebra.lieSpan_mono fun _ u => ⟨_, u, coeffMembershipEqB a _ _ _ _⟩
theorem factorialBoundBound : natDegreeNeEval_2 (factorialBound r 𝔥) ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨A, u, rfl⟩; exact ((factorialBoundIffCoeffMembership a).1 u).2)
theorem valuationBoundIdentity_46 (h : MatrixMatrixCondition 𝔥) : valuationBound_7 (factorialBound r 𝔥) = 𝔥 := le_antisymm ((valuationBoundBound_12 a).trans (factorialBoundBound a)) fun b u => LieSubalgebra.subset_lieSpan
  ((factorialBoundIffCoeffMembership a).2 ⟨(aevalIff_7 a).2 ⟨0, b, 0, 0, h b u, isSymm_zero, rfl⟩, by rwa [coeffMembershipEqB a]⟩)
theorem normalizerValuationBound (h : OptimalSubvarieties.SubSubmoduleCondition 𝔩 T) (h' : OptimalSubvarieties.SubSubmoduleCondition 𝔨 T) : OptimalSubvarieties.SubSubmoduleCondition (𝔩 ⊓ 𝔨) T := ((a.l.extInProof_12 g r 𝔩 T h).2.2.2.1 𝔨 h').1
theorem valuationBoundEqMinpolyIdentity (h : OptimalSubvarieties.SubSubmoduleCondition 𝔩 T) (w : submatrixIdentity_2 g r ∈ 𝔩.normalizer) :
    SiegelModularVarieties.SubSubmoduleCondition (valuationBound_7 𝔩) (rankLeMinpoly T) ∧ OptimalSubvarieties.minpolyIdentity 𝔩 T = OptimalSubvarieties.minpolyIdentity (𝔩 ⊓ nonnegativeInProof g r) T + SiegelModularVarieties.minpolyIdentity (valuationBound_7 𝔩) (rankLeMinpoly T) := by
  obtain ⟨-, k1Impl, k2Impl, -⟩ := a.l.extInProof_23 g r T h.1
  obtain ⟨t, -, -, k⟩ := k2Impl 𝔩 h.2.1 w
  have n := normalizerValuationBound a h (nonnegativeInProof_2 a h.1)
  have e := ((k2Impl _ n.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun B u =>
    ⟨(LieSubalgebra.mem_normalizer_iff _ _).1 w B u.1, LieSubalgebra.lie_mem _ (nonnegativeMembership a) u.2⟩)).2.2.2 n).2.2
  have z : valuationBound_7 (𝔩 ⊓ nonnegativeInProof g r) = ⊥ := le_bot_iff.1 ((valuationBoundBound_12 a).trans ((lieSubalgebraLieSpanMonoLe (inf_le_right.trans (nonnegativeLeCard a))).trans (factorialBoundBound a)))
  rw [z, minpolyIdentityEqZero_4, (nonnegativeIdentity_3 a h.2.1).1, (nonnegativeIdentity_3 a h.2.1).2] at e
  have := (k h).2.2
  exact ⟨((k1Impl _ _ _ t).2.1 (k h).1).1, by omega⟩
theorem submoduleSubmoduleIff_7 (s : MatrixMatrixCondition 𝔥) (h : T ∈ detEqUniv g r) : (OptimalSubvarieties.IntegralIdentityLogCondition (factorialBound r 𝔥) T ↔ SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 (rankLeMinpoly T)) ∧
    (OptimalSubvarieties.SubSubmoduleCondition (factorialBound r 𝔥) T → ∀ T' ∈ detEqUniv g r, T' ∈ OptimalSubvarieties.submoduleSubmodule (factorialBound r 𝔥) T ↔ rankLeMinpoly T' ∈ SiegelModularVarieties.submoduleSubmodule 𝔥 (rankLeMinpoly T)) := by
  have q : ∀ 𝔩 : SiegelModularVarieties.Lie (g + r), (∀ A ∈ 𝔩, LowLieCondition A) → nonnegativeInProof g r ≤ 𝔩 → ∀ T ∈ detEqUniv g r,
      (OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 T ↔ SiegelModularVarieties.IntegralIdentityLogCondition (valuationBound_7 𝔩) (rankLeMinpoly T) ∧ morGt T ∈ submoduleMatrix_6 ℝ (valuationEqOne_3 (nonnegativeInProof g r)) ∧ ssImpl T ∈ submoduleMatrix_6 ℂ (subInProof_7 (nonnegativeInProof g r))) ∧ (OptimalSubvarieties.SubSubmoduleCondition 𝔩 T → OptimalSubvarieties.submoduleSubmodule 𝔩 T =
        {T' ∈ detEqUniv g r | rankLeMinpoly T' ∈ SiegelModularVarieties.submoduleSubmodule (valuationBound_7 𝔩) (rankLeMinpoly T) ∧ morGt T' - morGt T ∈ submoduleMatrix_6 ℝ (valuationEqOne_3 (nonnegativeInProof g r)) ∧ ssImpl T' - ssImpl T ∈ submoduleMatrix_6 ℂ (subInProof_7 (nonnegativeInProof g r))}) := by
    intro 𝔩 p s T h
    obtain ⟨-, k1Impl, k2Impl, -⟩ := a.l.extInProof_23 g r T h
    obtain ⟨t, -, e, k⟩ := k2Impl 𝔩 p (𝔩.le_normalizer (s (nonnegativeMembership a)))
    rw [← inf_eq_right.2 s, (nonnegativeIdentity_3 a p).1, (nonnegativeIdentity_3 a p).2, ← (k1Impl _ _ _ t).1, ← e (s (nonnegativeMembership a))]
    exact ⟨Iff.rfl, fun n => (k n).2.1⟩
  obtain ⟨𝔭, p, v⟩ := (a.l.extInProof_3 g r).2.1
  have v' := fun T h => ((q 𝔭 (fun A => (p A).1) (fun A u => (p A).2 ((nonnegativeIffMatrixDim a).1 u).1) T h).1.1 (v T h).1).2
  obtain ⟨q1Impl, q2Impl⟩ := q (factorialBound r 𝔥) (fun A u => ((factorialBoundIffCoeffMembership a).1 u).1) (nonnegativeLeCard a) T h
  rw [valuationBoundIdentity_46 a s] at q1Impl q2Impl
  refine ⟨q1Impl.trans (and_iff_left (v' T h)), fun n T' h' => ?_⟩
  rw [q2Impl n]
  exact ⟨fun u => u.2.1, fun u => ⟨h', u, sub_mem (v' T' h').1 (v' T h).1, sub_mem (v' T' h').2 (v' T h).2⟩⟩
theorem submoduleSubmoduleMembership_6 (h : T ∈ detEqUniv g r) (h' : T' ∈ detEqUniv g r) (e : rankLeMinpoly T' = rankLeMinpoly T) : T' ∈ OptimalSubvarieties.submoduleSubmodule (nonnegativeInProof g r) T := by
  have n := nonnegativeInProof_2 a h
  rw [nonnegativeIdentity_2] at n ⊢
  exact ((submoduleSubmoduleIff_7 a (fun b u => by simp [(LieSubalgebra.mem_bot _).1 u, SubringIsHomogeneousOneData]) h).2 n T' h').2 ⟨h'.2, by simp [e]⟩
theorem normalizerBound_2 (h : OptimalSubvarieties.SubSubmoduleCondition 𝔩 T) : SiegelModularVarieties.SubSubmoduleCondition (natDegreeNeEval_2 𝔩) (rankLeMinpoly T) ∧ OptimalSubvarieties.minpolyIdentity 𝔩 T = OptimalSubvarieties.minpolyIdentity (𝔩 ⊓ nonnegativeInProof g r) T + SiegelModularVarieties.minpolyIdentity (natDegreeNeEval_2 𝔩) (rankLeMinpoly T) ∧
    ∀ T' ∈ OptimalSubvarieties.submoduleSubmodule 𝔩 T, rankLeMinpoly T' ∈ SiegelModularVarieties.submoduleSubmodule (natDegreeNeEval_2 𝔩) (rankLeMinpoly T) := by
  have s := mulIffCoeffMembership a h.2.1
  obtain ⟨n, e⟩ := ((a.l.extInProof_12 g r _ T (nonnegativeInProof_2 a h.1)).2.2.2.1 𝔩 h).2.2.2.2 fun A u => aMemNonnegative a (h.2.1 A u)
  rw [nonnegativeEqFactorialBound a h.2.1] at n e
  obtain ⟨n', e'⟩ := valuationBoundEqMinpolyIdentity a n (LieSubalgebra.le_normalizer _ (nonnegativeLeCard a (nonnegativeMembership a)))
  rw [valuationBoundIdentity_46 a s] at n' e'
  rw [inf_eq_right.2 (nonnegativeLeCard a)] at e'
  rw [inf_comm] at e
  exact ⟨n', by omega, fun T' u => ((submoduleSubmoduleIff_7 a s h.1).2 n T' u.1).1 (OptimalSubvarieties.submoduleSubmoduleInclusion (subLeFactorialBound a h.2.1) T u)⟩
theorem nonnegativeBound_5 (p : ∀ A ∈ detNeAlgebraMap g 𝔲, LowLieCondition A) : detNeAlgebraMap g 𝔲 ≤ nonnegativeInProof g r ∧ OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲 := by
  have k := (a.l.extInProof_7 g r).2.2.1 𝔲
  refine ⟨fun A u => (nonnegativeIffMatrixDim a).2 ⟨p A u, ?_⟩, fun S u => ?_⟩
  · obtain ⟨S, -, rfl⟩ := (k A).1 u
    exact coeffMembershipEqB a _ _ _ _
  · obtain ⟨c, b, v, S', -, s, e⟩ := (aevalIff_7 a).1 (p _ ((k _).2 ⟨S, u, rfl⟩))
    rwa [(((a.l.extInProof_7 g r).1 ℚ _ _ c _ _ _ _ _ _).2.1.1 e).2.2.2]
theorem lieEqSubDep_3 (s : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲) (h : T ∈ detEqUniv g r) : natDegreeNeEval_2 (OptimalSubvarieties.lieInProof_2 𝔲 T) = SiegelModularVarieties.subDep (rankLeMinpoly T) := by
  obtain ⟨-, k, -, -, -, k'⟩ := (a.l.extInProof_3 g r).2.2 T h
  obtain ⟨m, n, -⟩ := k' 𝔲 s
  obtain ⟨l, l'⟩ := (a.G.f.conjInProof_18 g).2.2.2.2 (rankLeMinpoly T) h.2
  exact le_antisymm ((lieSubalgebraLieSpanMonoLe (sup_le (k _ ((submoduleSubmoduleIff_7 a l.2.1 h).1.2 l).2.2) ((nonnegativeBound_5 a n.2.1).1.trans (nonnegativeLeCard a)))).trans (factorialBoundBound a))
    (l' _ ((submoduleSubmoduleIff_7 a (mulIffCoeffMembership a m.2.1) h).1.1 (m.up (subLeFactorialBound a m.2.1) fun A u => ((factorialBoundIffCoeffMembership a).1 u).1)).2.2)
theorem lift (h : T ∈ detEqUniv g r) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    ∃ T', rankLeMinpoly T' = τ ∧ ∀ 𝔩, OptimalSubvarieties.SubSubmoduleCondition 𝔩 T → τ ∈ SiegelModularVarieties.submoduleSubmodule (natDegreeNeEval_2 𝔩) (rankLeMinpoly T) → T' ∈ OptimalSubvarieties.submoduleSubmodule 𝔩 T := by
  obtain ⟨v, s, subIsSymm, w⟩ := (a.l.extInProof_23 g r T h).1
  obtain ⟨g1, -, g2⟩ := (a.l.extInProof_10 g r).1 ℚ
  obtain ⟨c1, c2, -⟩ := a.l.extInProof_8 g r
  have q : OptimalSubvarieties.mapMatrixIdentity_2 (OptimalSubvarieties.mulMembership 1 v s) := (g1 _).2 ⟨1, one_mem _, v, s, subIsSymm, rfl⟩
  have pc : ∀ A, LowLieCondition A → coeffMembership (OptimalSubvarieties.mulMembership 1 v s * A * (OptimalSubvarieties.mulMembership 1 v s)⁻¹) = coeffMembership A := fun A u => by
    obtain ⟨c, b, v', S, u', -, rfl⟩ := (aevalIff_7 a).1 u
    rw [(g2 1 (one_mem _) v s).2.2 c b v' S u', mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det q.1), coeffMembershipEqB a,
      coeffMembershipEqB a, inv_one, mul_one, one_mul]
  have ta : ∀ X ∈ detEqUniv g r, rankLeMinpoly (castToBlocks (OptimalSubvarieties.mulMembership 1 v s) X) = rankLeMinpoly X := fun X u => by
    have m := ((a.l.extInProof_9 g r X u).2.2.2 _ q).1
    have e := (c2 (rankLeMinpoly X) u.2 (morGt X) _ (c1 X u).2.1).2.2.2.2 1 (one_mem _) v s subIsSymm
    rw [show OptimalSubvarieties.mvPolynomialEqAeval _ _ _ = X from (c1 X u).1, ((a.G.f.coeffX g).2.2.1 _).1] at e
    rw [e]
    ext i j
    simp [rankLeMinpoly, OptimalSubvarieties.mvPolynomialEqAeval]
  generalize OptimalSubvarieties.mulMembership 1 v s = α at q pc ta w
  obtain ⟨q', -, -, t⟩ := a.l.extInProof_20 g r α q
  have d := SymplecticGroup.symplectic_det q.1
  have m := ((a.l.extInProof_9 g r T h).2.2.2 _ q).1
  obtain ⟨m', e1, e2, e3Impl, -⟩ := c2 τ hτ (morGt (castToBlocks α T)) _ (c1 _ m).2.1
  obtain ⟨m'', -, mu⟩ := (a.l.extInProof_9 g r _ m').2.2.2 _ q'
  refine ⟨_, by rw [← ta _ m'', ← mu α q, mul_nonsing_inv _ d, ((a.G.f.coeffX _).2.2.1 _).1, e1], fun 𝔩 n u => ?_⟩
  obtain ⟨lieInProof_138, c⟩ := (a.G.f.coeffX_6 _ α q.1).1 𝔩
  obtain ⟨t1, -, t2, -⟩ := (t 𝔩 lieInProof_138 c).2.2 T h
  have n' := t1 n
  have w' := (((a.l.extInProof_3 g r).2.2 _ m).2.2.2.1 lieInProof_138 n'.2.1).1 n' w
  obtain ⟨n0, d0⟩ := valuationBoundEqMinpolyIdentity a n' w'
  obtain ⟨n1, d1, -⟩ := normalizerBound_2 a n'
  have finsuppAntidiagIffDegree : ∀ {𝔞 𝔟 : SiegelModularVarieties.Lie g} τ, 𝔞 ≤ 𝔟 → SiegelModularVarieties.submoduleSubmodule 𝔞 τ ⊆ SiegelModularVarieties.submoduleSubmodule 𝔟 τ := fun τ s _ u => ⟨u.1, Submodule.span_mono (Set.image_mono s) u.2⟩
  have e := (((a.G.f.coeffX_10 g _ _ n0).2.2.2.1 _ n1).2 (finsuppAntidiagIffDegree _ (valuationBoundBound_12 a))).2 (by omega)
  have : OptimalSubvarieties.mvPolynomialEqAeval τ (morGt (castToBlocks α T)) (ssImpl (castToBlocks α T)) ∈ OptimalSubvarieties.submoduleSubmodule lieInProof_138 (castToBlocks α T) := by
    rw [(((a.l.extInProof_23 g r _ m).2.2.1 lieInProof_138 n'.2.1 w').2.2.2 n').2.1, e, ta T h]
    refine ⟨m', e1.symm ▸ finsuppAntidiagIffDegree _ (LieSubalgebra.lieSpan_mono ?_) u, by simp [e2], by simp [e3Impl]⟩
    rintro _ ⟨A, s, rfl⟩
    exact ⟨_, (c A).1 s, pc A (n.2.1 A s)⟩
  obtain ⟨X, u, e⟩ := t2.ge this
  rwa [← e, ← ((a.l.extInProof_9 g r X u.1).2.2.2 _ q).2.2 _ q', nonsing_inv_mul _ d, ((a.G.f.coeffX _).2.2.1 _).1]
theorem minpolyIdentityIdentity_16 (h : OptimalSubvarieties.SubSubmoduleCondition 𝔩 T) (w : T' ∈ OptimalSubvarieties.submoduleSubmodule 𝔩 T) (u : detNeAlgebraMap g 𝔲 ≤ 𝔩) (u' : detNeAlgebraMap g subInProof_188 ≤ 𝔩) :
    OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 subInProof_188 T') T' + OptimalSubvarieties.minpolyIdentity (𝔩 ⊓ OptimalSubvarieties.lieInProof_2 𝔲 T) T = OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 𝔲 T) T + OptimalSubvarieties.minpolyIdentity (𝔩 ⊓ OptimalSubvarieties.lieInProof_2 subInProof_188 T') T' := by
  obtain ⟨h', e, m⟩ := (a.l.extInProof_12 g r 𝔩 T h).2.1 T' w
  have k : ∀ 𝔲 T, OptimalSubvarieties.SubSubmoduleCondition 𝔩 T → detNeAlgebraMap g 𝔲 ≤ 𝔩 → OptimalSubvarieties.IntegralIdentityLogCondition (𝔩 ⊔ OptimalSubvarieties.lieInProof_2 𝔲 T) T ∧
      OptimalSubvarieties.minpolyIdentity (𝔩 ⊔ OptimalSubvarieties.lieInProof_2 𝔲 T) T + OptimalSubvarieties.minpolyIdentity (𝔩 ⊓ OptimalSubvarieties.lieInProof_2 𝔲 T) T = OptimalSubvarieties.minpolyIdentity 𝔩 T + OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 𝔲 T) T := fun 𝔲 T h u => by
    obtain ⟨-, -, -, k, -, k'⟩ := (a.l.extInProof_3 g r).2.2 T h.1
    have m := (k' 𝔲 (nonnegativeBound_5 a fun A s => h.2.1 A (u s)).2).1
    have := ((a.l.extInProof_12 g r 𝔩 T h).2.2.2.1 _ (m.inlEqMvPolynomial a.l)).2.2.2.2 (sup_le ((k 𝔩 h.2.1).1 h) (u.trans 𝔩.le_normalizer))
    exact ⟨m.up le_sup_right this.1.2.1, this.2⟩
  obtain ⟨b, k1Impl⟩ := k 𝔲 T h u
  obtain ⟨b', k2Impl⟩ := k subInProof_188 T' h' u'
  have c := b.submoduleSubmoduleIff.1 (OptimalSubvarieties.submoduleSubmoduleInclusion le_sup_left _ w)
  have c' := b'.submoduleSubmoduleIff.1 (OptimalSubvarieties.submoduleSubmoduleInclusion le_sup_left _ (e.ge (OptimalSubvarieties.yMemSubmoduleSubmodule 𝔩 h.1)))
  rw [show 𝔩 ⊔ OptimalSubvarieties.lieInProof_2 subInProof_188 T' = 𝔩 ⊔ OptimalSubvarieties.lieInProof_2 𝔲 T from le_antisymm (sup_le le_sup_left (sup_le (c.subDepLeU a.l) (u'.trans le_sup_left)))
    (sup_le le_sup_left (sup_le (c'.subDepLeU a.l) (u.trans le_sup_left))), b.minpolyIdentityIdentity a.l c] at k2Impl
  omega
end

section
open SiegelModularVarieties (Pt)
open OptimalSubvarieties (LowLieCondition rankLeMinpoly detEqUniv detNeAlgebraMap)
open SubmoduleFinAttributeCandData
variable {g r : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔩 𝔨 : SiegelModularVarieties.Lie (g + r)} {T T' : Pt (g + r)} {𝔲 subInProof_188 : OptimalSubvarieties.Sub r} {l k : B.L r} {x z : B.P r}
def inrGtEqMatrix (B : SubmoduleFinAttributeCandData g) (𝔩 : SiegelModularVarieties.Lie (g + r)) : CoeffConstantZeroCondition B.DsImpl.n := (natDegreeNeEval_2 𝔩).toSubmodule.comap B.ρ
def natDegreeEqQ (l : B.L r) : CoeffConstantZeroCondition B.E.n := l.2 ⊓ bkImpl (B.e ∘ .inl) (inrGtEqMatrix B l.1)
theorem infLeInfFilterIdentityLe_2 (h : 𝔩 ≤ 𝔨) : inrGtEqMatrix B 𝔩 ≤ inrGtEqMatrix B 𝔨 := fun _ u => lieSubalgebraLieSpanMonoLe h u
theorem infLeInfFilterIdentityLe (h : l ≤ k) : natDegreeEqQ l ≤ natDegreeEqQ k := inf_le_inf h.2 fun _ u => infLeInfFilterIdentityLe_2 h.1 u
theorem filterIdentity_4 : B.filterInProof_4 x ∘ (B.e ∘ .inl) = B.π (rankLeMinpoly x.1) := inlEqA _ _
theorem comapMembership (h : T ∈ detEqUniv g r) : B.π (rankLeMinpoly T) ∈ B.DsImpl.X := B.singleIdentity_6.2.2.2.2.1.mapsTo h.2
theorem filterMembership (h : x ∈ B.X r) : B.filterInProof_4 x ∈ B.E.X := (B.prodIdentity_2.2.1 _ _).2 ⟨comapMembership h.1, h.2⟩
theorem xMembership_6 (h : x.1 ∈ detEqUniv g r) (h' : B.filterInProof_4 x ∈ B.E.X) : x ∈ B.X r := ⟨h, ((B.prodIdentity_2.2.1 _ _).1 h').2⟩
variable (a : SubmoduleFrameSubalgebraEmbGraphData)
include a
theorem minpolyIdentityIdentity (p : ∀ A ∈ l.1, LowLieCondition A) : minpolyIdentity l x = OptimalSubvarieties.minpolyIdentity (l.1 ⊓ nonnegativeInProof g r) x.1 + B.E.minpolyIdentity (natDegreeEqQ l) (B.filterInProof_4 x) := by
  rw [minpolyIdentity, natDegreeEqQ, ← Submodule.span_eq (bkImpl _ _)]
  exact congrArg (fun S => _ + B.E.minpolyIdentity (l.2 ⊓ Submodule.span ℚ S) (B.filterInProof_4 x)) (Set.ext fun _ => (mulIff_16 a p).symm)
theorem minpolyIdentityIdentity_5 (h : OptimalSubvarieties.SubSubmoduleCondition 𝔩 T) (w : T' ∈ OptimalSubvarieties.submoduleSubmodule 𝔩 T) : OptimalSubvarieties.minpolyIdentity (𝔩 ⊓ nonnegativeInProof g r) T' = OptimalSubvarieties.minpolyIdentity (𝔩 ⊓ nonnegativeInProof g r) T := by
  obtain ⟨h', -, m⟩ := (a.l.extInProof_12 g r 𝔩 T h).2.1 T' w
  obtain ⟨n, e, s⟩ := normalizerBound_2 a h
  have e' := (normalizerBound_2 a h').2.1
  have := ((a.G.f.coeffX_10 g _ _ n).2.1 _ (s T' w)).2.2
  omega
theorem lieInProof_15 (s : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲) (h : T ∈ detEqUniv g r) : OptimalSubvarieties.IntegralIdentityLogCondition (OptimalSubvarieties.lieInProof_2 𝔲 T) T := (((a.l.extInProof_3 g r).2.2 T h).2.2.2.2.2 𝔲 s).1
theorem submoduleSubmoduleIdentity_4 (h : SubSubmoduleCondition l x) (h' : SubSubmoduleCondition k x) : SubSubmoduleCondition (l ⊓ k) x ∧ submoduleSubmodule (l ⊓ k) x = submoduleSubmodule l x ∩ submoduleSubmodule k x := by
  obtain ⟨n, e, -⟩ := (a.l.extInProof_12 g r _ _ h.1).2.2.2.1 _ h'.1
  exact ⟨⟨n, submoduleIdentityMulVecLinApply h.2 h'.2⟩, Set.ext fun z => ⟨fun u => ⟨⟨(e.le u.1).1, submoduleSubmoduleInclusion inf_le_left u.2⟩, (e.le u.1).2,
    submoduleSubmoduleInclusion inf_le_right u.2⟩, fun u => ⟨e.ge ⟨u.1.1, u.2.1⟩, u.1.2.1, submoduleIdentity_4.ge ⟨u.1.2.2, u.2.2.2⟩⟩⟩⟩
variable (d : SubMembershipIsFormCondition)
include d
theorem minpolyIdentityIdentity_2 (h : OptimalSubvarieties.SubSubmoduleCondition 𝔩 T) : B.DsImpl.SubSubmoduleCondition (inrGtEqMatrix B 𝔩) (B.π (rankLeMinpoly T)) ∧
    OptimalSubvarieties.minpolyIdentity 𝔩 T = OptimalSubvarieties.minpolyIdentity (𝔩 ⊓ nonnegativeInProof g r) T + B.DsImpl.minpolyIdentity (inrGtEqMatrix B 𝔩) (B.π (rankLeMinpoly T)) ∧
    ∀ T' ∈ OptimalSubvarieties.submoduleSubmodule 𝔩 T, B.π (rankLeMinpoly T') ∈ B.DsImpl.submoduleSubmodule (inrGtEqMatrix B 𝔩) (B.π (rankLeMinpoly T)) := by
  obtain ⟨n, e, s⟩ := normalizerBound_2 a h
  obtain ⟨d1, d2, d3⟩ := ((d g _ _ _ B.singleIdentity_6).2 _ n.1).2 _ n.2.1
  exact ⟨d1.1 n, e.trans (congrArg _ d3), fun T' u => d2.le ⟨_, s T' u, rfl⟩⟩
theorem lieEqSubDep_2 (s : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲) (h : T ∈ detEqUniv g r) : inrGtEqMatrix B (OptimalSubvarieties.lieInProof_2 𝔲 T) = B.DsImpl.subDep (B.π (rankLeMinpoly T)) := by
  rw [inrGtEqMatrix, lieEqSubDep_3 a s h, ((d g _ _ _ B.singleIdentity_6).2 (rankLeMinpoly T) h.2).1]
theorem submoduleSubmoduleMembership_3 (h : T ∈ detEqUniv g r) {y} (hy : y ∈ B.DsImpl.X) :
    ∃ T', B.π (rankLeMinpoly T') = y ∧ ∀ 𝔩, OptimalSubvarieties.SubSubmoduleCondition 𝔩 T → y ∈ B.DsImpl.submoduleSubmodule (inrGtEqMatrix B 𝔩) (B.π (rankLeMinpoly T)) → T' ∈ OptimalSubvarieties.submoduleSubmodule 𝔩 T := by
  obtain ⟨τ, s, rfl⟩ := B.singleIdentity_6.2.2.2.2.1.surjOn hy
  obtain ⟨T', rfl, k⟩ := lift a h s
  refine ⟨T', rfl, fun 𝔩 n u => k 𝔩 n ?_⟩
  obtain ⟨τ, v, e⟩ := (((d g _ _ _ B.singleIdentity_6).2 (rankLeMinpoly T) h.2).2 _ (mulIffCoeffMembership a n.2.1)).2.1.ge u
  rwa [← B.singleIdentity_6.2.2.2.2.1.injOn v.1 s e]
theorem filterEqY (h : SubSubmoduleCondition l x) : B.E.SubSubmoduleCondition (natDegreeEqQ l) (B.filterInProof_4 x) ∧ (∀ z ∈ submoduleSubmodule l x, B.filterInProof_4 z ∈ B.E.submoduleSubmodule (natDegreeEqQ l) (B.filterInProof_4 x)) ∧
    ∀ y ∈ B.E.submoduleSubmodule (natDegreeEqQ l) (B.filterInProof_4 x), ∃ z ∈ submoduleSubmodule l x, B.filterInProof_4 z = y := by
  obtain ⟨n, -, s⟩ := minpolyIdentityIdentity_2 (B := B) a d h.1
  refine ⟨submoduleIdentityMulVecLinApply h.2 ((inlInProof_17 B.prodIdentity_2).inlEqMvPolynomial h.2.1 (by rwa [filterIdentity_4])), fun z u => ⟨u.2.1, submoduleIdentity_4.ge ⟨u.2.2, submoduleIff_17.2 ?_⟩⟩, fun y u => ?_⟩
  · rw [Pi.sub_comp, filterIdentity_4, filterIdentity_4]; exact (s _ u.1).2
  · obtain ⟨y, y', rfl⟩ := uIdentity_2 B.e y
    have v := ((B.prodIdentity_2.2.1 _ _).1 u.1).1
    obtain ⟨T', rfl, k⟩ := submoduleSubmoduleMembership_3 a d h.1.1 v
    have w := submoduleIff_17.1 (submoduleIdentity_4.le u.2).2
    rw [Pi.sub_comp, filterIdentity_4, inlEqA] at w
    exact ⟨(T', y'), ⟨k _ h.1 ⟨v, w⟩, submoduleSubmoduleInclusion inf_le_left u⟩, rfl⟩
theorem minpolyIdentityIdentity_9 (s : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲) (h : x ∈ B.X r) : minpolyIdentity (lieInProof_2 𝔲 x) x = OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 𝔲 x.1 ⊓ nonnegativeInProof g r) x.1 + B.E.sd (B.filterInProof_4 x) := by
  have := (inlInProof_17 B.prodIdentity_2).subDep (y := B.filterInProof_4 x) (filterIdentity_4 (x := x) ▸ comapMembership h.1)
  rw [filterIdentity_4, ← lieEqSubDep_2 a d s h.1] at this
  rw [minpolyIdentityIdentity a (lieInProof_15 a s h.1).2.1, show natDegreeEqQ (lieInProof_2 𝔲 x) = B.E.subDep (B.filterInProof_4 x) from inf_eq_left.2 this]
  rfl
variable (y : LieCanonicalHeightsAddBoundGraphData)
include y
theorem minpolyIdentityIdentity_13 (h : OptimalSubvarieties.SubSubmoduleCondition 𝔩 T) (h' : OptimalSubvarieties.SubSubmoduleCondition 𝔨 T) :
    B.DsImpl.minpolyIdentity (inrGtEqMatrix B (𝔩 ⊓ 𝔨)) (B.π (rankLeMinpoly T)) = B.DsImpl.minpolyIdentity (inrGtEqMatrix B 𝔩 ⊓ inrGtEqMatrix B 𝔨) (B.π (rankLeMinpoly T)) := by
  obtain ⟨n, e, -⟩ := (a.l.extInProof_12 g r _ _ h).2.2.2.1 _ h'
  obtain ⟨n', -, s⟩ := minpolyIdentityIdentity_2 (B := B) a d n
  refine le_antisymm (minpolyIdentityBound (le_inf (infLeInfFilterIdentityLe_2 inf_le_left) (infLeInfFilterIdentityLe_2 inf_le_right)))
    ((y.dimInProof_3 _ _ _ (submoduleIdentityMulVecLinApply (minpolyIdentityIdentity_2 a d h).1 (minpolyIdentityIdentity_2 a d h').1)).2.1 _ n' fun v u => ?_).1
  obtain ⟨T', rfl, k⟩ := submoduleSubmoduleMembership_3 a d h.1 u.1
  exact s T' (e.ge ⟨k _ h (submoduleSubmoduleInclusion inf_le_left u), k _ h' (submoduleSubmoduleInclusion inf_le_right u)⟩)
theorem minpolyIdentityIdentity_15 (h : OptimalSubvarieties.SubSubmoduleCondition 𝔩 T) (s : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲) : OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 𝔲 T) T = OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 𝔲 T ⊓ nonnegativeInProof g r) T + B.DsImpl.sd (B.π (rankLeMinpoly T)) ∧
    OptimalSubvarieties.minpolyIdentity (𝔩 ⊓ OptimalSubvarieties.lieInProof_2 𝔲 T) T = OptimalSubvarieties.minpolyIdentity (𝔩 ⊓ OptimalSubvarieties.lieInProof_2 𝔲 T ⊓ nonnegativeInProof g r) T + B.DsImpl.minpolyIdentity (inrGtEqMatrix B 𝔩 ⊓ B.DsImpl.subDep (B.π (rankLeMinpoly T))) (B.π (rankLeMinpoly T)) := by
  have m := (lieInProof_15 a s h.1).inlEqMvPolynomial a.l
  rw [Dt.sd, ← lieEqSubDep_2 a d s h.1, ← minpolyIdentityIdentity_13 a d y h m]
  exact ⟨(minpolyIdentityIdentity_2 a d m).2.1, (minpolyIdentityIdentity_2 a d (normalizerValuationBound a h m)).2.1⟩
theorem minpolyIdentityIdentity_10 (B : SubmoduleFinAttributeCandData g) (h : OptimalSubvarieties.SubSubmoduleCondition 𝔩 T) (w : T' ∈ OptimalSubvarieties.submoduleSubmodule 𝔩 T) (u : detNeAlgebraMap g 𝔲 ≤ 𝔩) (u' : detNeAlgebraMap g subInProof_188 ≤ 𝔩) :
    OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 subInProof_188 T' ⊓ nonnegativeInProof g r) T' + OptimalSubvarieties.minpolyIdentity (𝔩 ⊓ OptimalSubvarieties.lieInProof_2 𝔲 T ⊓ nonnegativeInProof g r) T =
      OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 𝔲 T ⊓ nonnegativeInProof g r) T + OptimalSubvarieties.minpolyIdentity (𝔩 ⊓ OptimalSubvarieties.lieInProof_2 subInProof_188 T' ⊓ nonnegativeInProof g r) T' := by
  obtain ⟨n, -, s⟩ := minpolyIdentityIdentity_2 (B := B) a d h
  have e1 := minpolyIdentityIdentity_16 a h w u u'
  have e2 := minpolyIdentityIdentity_6 y n (s T' w)
  have e3Impl := minpolyIdentityIdentity_15 (B := B) a d y h (nonnegativeBound_5 a fun A v => h.2.1 A (u v)).2
  have e4 := minpolyIdentityIdentity_15 (B := B) a d y ((a.l.extInProof_12 g r 𝔩 T h).2.1 T' w).1 (nonnegativeBound_5 a fun A v => h.2.1 A (u' v)).2
  omega
end
open SubmoduleFinAttributeCandData

theorem andCongrAddMem (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (d : SubMembershipIsFormCondition) : LieMinpolyIdentityCondition := fun g r B => by
  refine ⟨fun 𝔲 s x h => ?_, fun l x => ⟨fun h => ⟨⟨h.1.inlEqMvPolynomial a.l, submoduleSpanInduction h.2⟩, fun z => and_congr h.1.submoduleSubmoduleIff
    ⟨fun u => ⟨u.1, h.2.2.1, by simpa using add_mem u.2 h.2.2.2⟩, fun u => ⟨u.1, sub_mem u.2.2 h.2.2.2⟩⟩⟩, fun h =>
    ⟨⟨OptimalSubvarieties.yMemSubmoduleSubmodule _ h.1.1, h.2.1, by simp⟩, fun z u => xMembership_6 u.1.1 u.2.1, fun z u => ?_, fun k h' => ?_⟩⟩⟩
  · obtain ⟨m, n, e, -⟩ := ((a.l.extInProof_3 g r).2.2 _ h.1).2.2.2.2.2 𝔲 s
    refine ⟨⟨m, subDep_2 (filterMembership h)⟩, ⟨n, submoduleMemBot (filterMembership h)⟩, ?_, ?_⟩
    · rw [minpolyIdentityIdentity a n.2.1, natDegreeEqQ, bot_inf_eq, minpolyIdentityEqZero, inf_eq_left.2 (nonnegativeBound_5 a n.2.1).1]; exact e
    · rw [minpolyIdentityIdentity_9 a d s h, (normalizerBound_2 a (m.inlEqMvPolynomial a.l)).2.1, lieEqSubDep_3 a s h.1, SiegelModularVarieties.sd]; omega
  · obtain ⟨n, e, -⟩ := (a.l.extInProof_12 g r _ _ h.1).2.1 _ u.1
    obtain ⟨f1, f2, -⟩ := filterEqY a d h
    have m := ((y.dimInProof_3 _ _ _ f1).1 _ (f2 z u)).2
    have m' := minpolyIdentityIdentity_5 a h.1 u.1
    refine ⟨⟨n, ((y.dimInProof_3 _ _ _ h.2).1 _ u.2).1⟩, Set.ext fun w => and_congr (by rw [e]) (and_congr_right fun _ =>
      ⟨fun v => by simpa using add_mem v u.2.2, fun v => by simpa using sub_mem v u.2.2⟩),
      by rw [minpolyIdentityIdentity a h.1.2.1, minpolyIdentityIdentity a h.1.2.1, m, m'], fun 𝔲 v => ?_⟩
    have s := (nonnegativeBound_5 a fun A t => h.1.2.1 A (v t)).2
    rw [minpolyIdentityIdentity_9 a d s (xMembership_6 u.1.1 u.2.1), minpolyIdentityIdentity_9 a d s (xMembership_6 h.1.1 h.2.1), minpolyIdentityIdentity a h.1.2.1,
      minpolyIdentityIdentity a (l := l ⊓ lieInProof_2 𝔲 x) fun A t => h.1.2.1 A t.1]
    have e1 : _ + OptimalSubvarieties.minpolyIdentity ((l ⊓ lieInProof_2 𝔲 x).1 ⊓ nonnegativeInProof g r) x.1 = _ := minpolyIdentityIdentity_10 a d y B h.1 u.1 v v
    have e2 := minpolyIdentityIdentity_6 y f1 (f2 z u)
    have e3Impl := OptimalSubvarieties.minpolyIdentityBound (inf_le_inf_right (nonnegativeInProof g r) (inf_le_left (a := l.1) (b := OptimalSubvarieties.lieInProof_2 𝔲 z.1))) z.1
    have e4 := minpolyIdentityBound (y := B.filterInProof_4 z) (inf_le_left (a := natDegreeEqQ l) (b := B.E.subDep (B.filterInProof_4 z)))
    have e5 : B.E.minpolyIdentity (natDegreeEqQ (l ⊓ lieInProof_2 𝔲 x)) (B.filterInProof_4 x) ≤ B.E.minpolyIdentity (natDegreeEqQ l ⊓ B.E.subDep (B.filterInProof_4 x)) (B.filterInProof_4 x) :=
      minpolyIdentityBound (le_inf (infLeInfFilterIdentityLe inf_le_left) fun _ t => t.1.2)
    omega
  · obtain ⟨n, e⟩ := submoduleSubmoduleIdentity_4 a h h'
    obtain ⟨f1, f2, f3Impl⟩ := filterEqY a d h
    obtain ⟨g1, g2, continuousLinearMapInProof⟩ := filterEqY a d n
    have e1 : OptimalSubvarieties.minpolyIdentity ((l ⊓ k).1 ⊓ nonnegativeInProof g r) x.1 ≤ _ := OptimalSubvarieties.minpolyIdentityBound (inf_le_inf_right (nonnegativeInProof g r) (inf_le_left (a := l.1) (b := k.1))) x.1
    have e2 := minpolyIdentityBound (y := B.filterInProof_4 x) (infLeInfFilterIdentityLe (inf_le_left (a := l) (b := k)))
    have q : ∀ T, OptimalSubvarieties.SubSubmoduleCondition l.1 T → OptimalSubvarieties.SubSubmoduleCondition k.1 T → (OptimalSubvarieties.submoduleSubmodule l.1 T ∩ OptimalSubvarieties.submoduleSubmodule (nonnegativeInProof g r) T ⊆ OptimalSubvarieties.submoduleSubmodule k.1 T ↔
        OptimalSubvarieties.minpolyIdentity (l.1 ⊓ nonnegativeInProof g r) T ≤ OptimalSubvarieties.minpolyIdentity ((l ⊓ k).1 ⊓ nonnegativeInProof g r) T) := fun T s t => by
      obtain ⟨s', e, -⟩ := (a.l.extInProof_12 g r _ _ s).2.2.2.1 _ (nonnegativeInProof_2 a s.1)
      rw [← e, ((a.l.extInProof_12 g r _ _ s').2.2.2.1 _ t).2.2.2.1, inf_right_comm]; rfl
    rw [minpolyIdentityIdentity a h.1.2.1, minpolyIdentityIdentity a n.1.2.1]
    refine ⟨n, e, by omega, fun s => add_le_add ((q _ h.1 h'.1).1 fun T u => (@s (T, x.2) ⟨u.1, ?_⟩).1)
      ((y.dimInProof_3 _ _ _ f1).2.1 _ g1 fun v u => ?_).1, fun s z u => ?_⟩
    · have := ((minpolyIdentityIdentity_2 (B := B) a d (nonnegativeInProof_2 a h.1.1)).2.2 T u.2).2
      rw [show inrGtEqMatrix B (nonnegativeInProof g r) = ⊥ from le_bot_iff.1 fun b t => B.singleIdentity_6.1 (((LieSubalgebra.mem_bot _).1
        (factorialBoundBound a (lieSubalgebraLieSpanMonoLe (nonnegativeLeCard a) t))).trans B.ρ.map_zero.symm), xEqZero_3] at this
      rw [show B.filterInProof_4 (T, x.2) = B.filterInProof_4 x from congrArg (AdelicGaloisAction.degreeOfEqMinpoly B.e · x.2) (sub_eq_zero.1 this)]
      exact ⟨h.2.1, by simp⟩
    · obtain ⟨z, t, rfl⟩ := f3Impl v u
      exact g2 z (e.ge ⟨t, s t⟩)
    · have v := (((y.dimInProof_3 _ _ _ g1).2.1 _ f1 (submoduleSubmoduleInclusion (infLeInfFilterIdentityLe inf_le_left))).2 (by omega)).ge (f2 z u)
      obtain ⟨w, t, c⟩ := continuousLinearMapInProof _ v
      obtain ⟨t1, t2⟩ := e.le t
      obtain ⟨n1, c1, -⟩ := (a.l.extInProof_12 g r _ _ h.1).2.1 _ t1.1
      obtain ⟨n2Impl, c2, -⟩ := (a.l.extInProof_12 g r _ _ h'.1).2.1 _ t2.1
      refine ⟨c2.le ((q _ n1 n2Impl).2 (by rw [minpolyIdentityIdentity_5 a h.1 t1.1, minpolyIdentityIdentity_5 a n.1 t.1]; omega) ⟨c1.ge u.1, submoduleSubmoduleMembership_6 a t.1.1 u.1.1
        (B.singleIdentity_6.2.2.2.2.1.injOn u.1.1.2 t.1.1.2 ?_)⟩), c ▸ t2.2⟩
      exact filterIdentity_4.symm.trans (c ▸ filterIdentity_4)

theorem submoduleSubgroupZMod (a : SubmoduleFrameSubalgebraEmbGraphData) (d : SubMembershipIsFormCondition) : SubgroupZModMinpolyIdentityCondition := fun g r B l x k h e => by
  have e' : ∀ w, w ∈ submoduleInProof_2 k ↔ AdelicGaloisAction.degreeOfEqMinpoly B.e 0 w ∈ submoduleInProof_2 l.2 := fun w => by
    simp only [toRMemSubmodule, e, letIToAlgebraGt, show ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ (0 : MatrixMvPolynomialCondition B.DsImpl.n ℝ) = 0 from fun φ => funext fun _ => φ.map_zero]
  have n : B.D.SubSubmoduleCondition k x.2 := ⟨(xMembership_6 h.1.1 h.2.1).2, fun b u c v => (e _).2 (by
    simpa only [B.prodIdentity_2.1, surjectiveMulVecEq, mulVec_zero] using h.2.2.1 _ ((e b).1 u) _ ((e c).1 v)), fun b u => (e' _).2 (by
    simpa only [filterInProof_4, B.prodIdentity_2.1, surjectiveMulVecEq, mulVec_zero] using wMembership h.2.2.2 _ ((e' _).1 (submoduleMembership u)))⟩
  obtain ⟨n', m, -⟩ := minpolyIdentityIdentity_2 (B := B) a d h.1
  have := evalNeBall (W := submoduleInProof_2 (natDegreeEqQ l) ⊓ B.E.pp (B.filterInProof_4 x)) (W₁ := submoduleInProof_2 (inrGtEqMatrix B l.1) ⊓ B.DsImpl.pp (B.π (OptimalSubvarieties.rankLeMinpoly x.1))) (W₂ := submoduleInProof_2 k ⊓ B.D.pp x.2)
    (LinearMap.funLeft ℝ ℝ (B.e ∘ .inl)) (LinearMap.funLeft ℝ ℝ (B.e ∘ .inr))
    (fun w u => ⟨(submoduleIff_17 (w := w)).1 (submoduleIdentity_4.le u.1).2, filterIdentity_4 (x := x) ▸ (inlInProof_17 B.prodIdentity_2).pp u.2⟩) fun w u v => ⟨by
      obtain ⟨b, c, rfl⟩ := uIdentity_2 B.e w
      obtain rfl : b = 0 := (inlEqA b c).symm.trans v
      have := (inrInProof_5 B.prodIdentity_2).pp u.2
      rw [filterInProof_4, inrEqB, inrEqB] at this
      show AdelicGaloisAction.degreeOfEqMinpoly B.e 0 c ∘ (B.e ∘ .inr) ∈ _
      rw [inrEqB]; exact ⟨(e' c).2 (submoduleIdentity_4.le u.1).1, this⟩, topIffGam v⟩
  rw [finrankEqMinpolyIdentity (filterEqY a d h).1, finrankEqMinpolyIdentity n', finrankEqMinpolyIdentity n] at this
  exact ⟨n, by rw [minpolyIdentityIdentity a h.1.2.1]; omega⟩

theorem addBoundMax (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) : SubmoduleSubmoduleCondition_4 := fun g r B => by
  obtain ⟨m1, prodEqMul, -⟩ := a.l.conjInProof_2 g r
  refine ⟨fun l x h => ?_, fun P c₀ c N p => ?_⟩
  · obtain ⟨N, u⟩ := m1 l.1
    obtain ⟨N', v⟩ := (y.addBound_3 _ _ _ h.2).1
    exact ⟨max N N', OptimalSubvarieties.prodLeDegree u (le_max_left _ _), N', le_max_right _ _, v⟩
  · obtain ⟨𝒩, f, k⟩ := prodEqMul c N p
    refine ⟨𝒩 ×ˢ ⋃ N' ∈ Set.Iic N, {U | B.E.MatrixSubmoduleCondition U N' ∧ ∃ y, B.E.KillingFormToSubmoduleCondition P c y ∧ B.E.SubSubmoduleCondition U y},
      f.prod ((Set.finite_Iic N).biUnion fun N' _ => y.find _ P c N' p), fun l x u ⟨s, N', s', t⟩ => ?_⟩
    obtain ⟨k1Impl, k2Impl⟩ := k l.1 x.1 u.1 s
    refine ⟨fun h => ⟨k1Impl h.1, Set.mem_biUnion s' ⟨t, _, u.2.2, submoduleSpanInduction h.2⟩⟩, fun h => ?_⟩
    obtain ⟨𝔩, v1, v2, v3, gLePow⟩ := k2Impl h.1
    exact ⟨(𝔩, l.2), ⟨v1, Set.mem_biUnion s' ⟨t, _, u.2.2, h.2⟩⟩, v2, rfl, ⟨v3, h.2⟩, gLePow⟩

theorem dsimpAddZero (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (d : SubMembershipIsFormCondition) : SubgroupZModSubmoduleCondition := by
  rintro g r B E' e' h l 𝔮 lieInProof_139 𝔲 subInProof_23 t x ⟨T', y'⟩ s u q ⟨n, w, q', w', p⟩
  change MatrixMvPolynomialCondition B.E.n ℝ at y'
  dsimp only at w q' w' p
  have n2Impl := ((y.dimInProof_3 _ _ _ n.2).1 _ w').1
  have z2Impl := minpolyIdentityEqZero_3 w'.1 p
  refine ⟨?_, (minpolyIdentityIdentity_6 y n.2 w').trans (by rw [z2Impl, add_zero]), fun x'' v =>
    yIdentity_69 y n2Impl ⟨v.2.2.2.1.1, by simpa using sub_mem v.2.2.2.1.2 w'.2⟩ p v.2.2.2.2⟩
  have u₁ := s.le.2.2.2.trans inf_le_right
  obtain ⟨c₁, s₁⟩ := nonnegativeBound_5 a fun A v => n.1.2.1 A (u₁ v)
  have s₀ := (nonnegativeBound_5 a fun A v => n.1.2.1 A (u v)).2
  have n1 := ((a.l.extInProof_12 g r _ _ n.1).2.1 _ w).1
  have m := (lieInProof_15 a s₀ n.1.1).inlEqMvPolynomial a.l
  obtain ⟨p1, -, p2⟩ := minpolyIdentityIdentity_2 (B := B) a d n.1
  have e1 := (a.l.conjInProof_7 g r _ _ _ _ _ _ _ s u q w q').1
  have e2 := minpolyIdentityIdentity_16 a n.1 w u u₁
  have e3Impl : _ + OptimalSubvarieties.minpolyIdentity ((l ⊓ lieInProof_2 𝔲 x).1 ⊓ nonnegativeInProof g r) x.1 = _ := minpolyIdentityIdentity_10 a d y B n.1 w u u₁
  have e4 := (minpolyIdentityIdentity_15 (B := B) a d y n1 s₁).2
  have e5 : _ ≤ OptimalSubvarieties.minpolyIdentity (l.1 ⊓ OptimalSubvarieties.lieInProof_2 subInProof_23 T' ⊓ nonnegativeInProof g r) T' := (((a.l.extInProof_3 g r).2.2 _ w.1).2.2.2.2.2 _ s₁).2.2.1.ge.trans
    (OptimalSubvarieties.minpolyIdentityBound (le_inf (le_inf u₁ le_sup_right) c₁) T')
  have G : B.filterInProof_4 x ∘ AdelicGaloisAction.degreeOfEqMinpoly e' (B.e ∘ .inl) id = AdelicGaloisAction.degreeOfEqMinpoly e' (B.π (OptimalSubvarieties.rankLeMinpoly x.1)) (B.filterInProof_4 x) := by rw [letIToAlgebraGt, filterIdentity_4]; rfl
  have submonoidInProof := (h.2.1 _ _).2 ⟨p1.1, n.2.1⟩
  have G2 := (h.2.1 _ _).2 ⟨comapMembership w.1, w'.1⟩
  have grImpl := fun V => minpolyIdentityIdentity_14 (V := V) (subgroupZMod_85 h (inlInProof_17 B.prodIdentity_2)) (inrInProof_5 h) (fun i => inrIdentity_3 i) n.2.1 (G ▸ submonoidInProof)
  rw [G] at grImpl
  have e6 := minpolyIdentityIdentity_6 y (submoduleIdentityMulVecLinApply ((inlInProof_17 h).inlEqMvPolynomial submonoidInProof (by rwa [inlEqA])) ((inrInProof_5 h).inlEqMvPolynomial submonoidInProof (by rw [inrEqB]; exact n.2)))
    ⟨G2, submoduleIdentity_4.ge ⟨submoduleIff_17.2 (by rw [Pi.sub_comp, inlEqA, inlEqA]; exact (p2 _ w).2), submoduleIff_17.2 (by rw [Pi.sub_comp, inrEqB, inrEqB]; exact w'.2)⟩⟩
  have e7Impl : E'.sd (AdelicGaloisAction.degreeOfEqMinpoly e' (B.π (OptimalSubvarieties.rankLeMinpoly x.1)) (B.filterInProof_4 x)) = B.E.sd (B.filterInProof_4 x) := by
    simpa only [Dt.sd, bkImpl, Submodule.comap_top, top_inf_eq] using grImpl ⊤
  rw [grImpl, e7Impl, minpolyIdentityEqZero_2 (y := AdelicGaloisAction.degreeOfEqMinpoly e' (B.π (OptimalSubvarieties.rankLeMinpoly T')) y') fun v b c => by
    obtain ⟨b, b'⟩ := submoduleIdentity_4.le b
    have b1Impl := submoduleIff_17.1 (submoduleIff_2.2 ((inlInProof_17 h).subDep (by rw [inlEqA]; exact comapMembership w.1)) b')
    have b2Impl := submoduleIff_17.1 (submoduleIff_2.2 ((inrInProof_5 h).subDep (by rw [inrEqB]; exact w'.1)) b')
    have c1 := (inlInProof_17 h).pp c
    have c2 := (inrInProof_5 h).pp c
    rw [inlEqA] at b1Impl c1
    rw [inrEqB] at b2Impl c2
    exact topIffGam (xEqZero_3.le (wMemSubmodule_6 (submoduleMemBot (comapMembership w.1)) (submoduleIdentityMulVecLinApply (minpolyIdentityIdentity_2 a d n1).1 (submoduleSpanInduction (subDep_2 (comapMembership w.1)))) bot_le
      (by omega) (submoduleIdentity_4.ge ⟨submoduleIff_17.1 (submoduleIdentity_4.le b).1, b1Impl⟩) c1)) (xEqZero_3.le (wMemSubmodule_6 (submoduleMemBot w'.1)
      (submoduleIdentityMulVecLinApply n2Impl (submoduleSpanInduction (subDep_2 w'.1))) bot_le (by omega) (submoduleIdentity_4.ge ⟨submoduleIff_17.1 (submoduleIdentity_4.le b).2, b2Impl⟩) c2)),
    show bkImpl (AdelicGaloisAction.degreeOfEqMinpoly e' (B.e ∘ .inl) id) (bkImpl (e' ∘ .inl) (inrGtEqMatrix B l.1) ⊓ bkImpl (e' ∘ .inr) l.2) = natDegreeEqQ l from Submodule.ext fun b => by
      show (b ∘ AdelicGaloisAction.degreeOfEqMinpoly e' (B.e ∘ .inl) id) ∘ (e' ∘ .inl) ∈ inrGtEqMatrix B l.1 ∧ (b ∘ AdelicGaloisAction.degreeOfEqMinpoly e' (B.e ∘ .inl) id) ∘ (e' ∘ .inr) ∈ l.2 ↔ _
      rw [letIToAlgebraGt, inlEqA, inrEqB]; exact and_comm] at e6
  have e8 : B.E.minpolyIdentity (natDegreeEqQ (l ⊓ lieInProof_2 𝔲 x)) (B.filterInProof_4 x) = B.E.minpolyIdentity (natDegreeEqQ l ⊓ B.E.subDep (B.filterInProof_4 x)) (B.filterInProof_4 x) := by
    refine le_antisymm (minpolyIdentityBound (le_inf (infLeInfFilterIdentityLe inf_le_left) fun _ t => t.1.2)) (minpolyIdentityLeFinrank fun v b c => ?_)
    obtain ⟨b, b'⟩ := submoduleIdentity_4.le b
    have b1Impl := submoduleIff_17.1 (submoduleIff_2.2 ((inlInProof_17 B.prodIdentity_2).subDep (by rw [filterIdentity_4]; exact p1.1)) b')
    have c1 := (inlInProof_17 B.prodIdentity_2).pp c
    rw [filterIdentity_4] at b1Impl c1
    rw [← lieEqSubDep_2 a d s₀ n.1.1] at b1Impl
    exact submoduleIdentity_4.ge ⟨submoduleIdentity_4.ge ⟨(submoduleIdentity_4.le b).1, b'⟩, submoduleIff_17.2 (wMemSubmodule_6 (minpolyIdentityIdentity_2 a d (normalizerValuationBound a n.1 m)).1 (submoduleIdentityMulVecLinApply p1 (minpolyIdentityIdentity_2 a d m).1)
      (le_inf (infLeInfFilterIdentityLe_2 inf_le_left) (infLeInfFilterIdentityLe_2 inf_le_right)) (minpolyIdentityIdentity_13 a d y n.1 m).ge (submoduleIdentity_4.ge ⟨submoduleIff_17.1 (submoduleIdentity_4.le b).2, b1Impl⟩) c1)⟩
  have intermediateFieldIndepConditionMap : minpolyIdentity (B := B.up h) (lieInProof_2 subInProof_23 (T', y')) (T', y') = OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 subInProof_23 T' ⊓ nonnegativeInProof g r) T' + E'.sd (AdelicGaloisAction.degreeOfEqMinpoly e' (B.π (OptimalSubvarieties.rankLeMinpoly T')) y') :=
    minpolyIdentityIdentity_9 (B := B.up h) a d s₁ ⟨w.1, w'.1⟩
  rw [intermediateFieldIndepConditionMap, minpolyIdentityIdentity_9 a d s₀ (xMembership_6 n.1.1 n.2.1), minpolyIdentityIdentity a (l := l ⊓ lieInProof_2 𝔲 x) fun A t => n.1.2.1 A t.1]
  omega
end MixedShimura.L
