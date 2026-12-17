import P.TranscendenceValuations.TranscendenceBasisValuations.IsLocalHomAdjoin

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set
variable {k K Ω σ τ ι : Type} [Field k] [Field K] [Field Ω] [Algebra k K]
theorem zeroLocusGt (k K : Type) [Field k] [Field K] [Algebra k K] [CharZero k] : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
section
variable [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K]
theorem IntermediateFieldCharZeroCondition.trans (a : IntermediateFieldCharZeroCondition k Ω) (b : IntermediateFieldCharZeroCondition Ω K) : IntermediateFieldCharZeroCondition k K :=
  have := fg_top_iff.1 a
  have := fg_top_iff.1 b
  fg_top_iff.2 (.comp k Ω K)
variable (Ω) in
theorem IntermediateFieldCharZeroCondition.top (a : IntermediateFieldCharZeroCondition k K) : IntermediateFieldCharZeroCondition Ω K :=
  have := fg_top_iff.1 a
  fg_top_iff.2 (.of_comp k Ω K)
theorem isTranscendenceBasisElim {t : τ → Ω} {y : σ → K} (a : IsTranscendenceBasis k t) (b : IsTranscendenceBasis Ω y) :
    IsTranscendenceBasis k (Sum.elim (algebraMap Ω K ∘ t) y) := by
  have := (a.sumElim_comp b).comp_equiv (Equiv.sumComm τ σ)
  convert this using 1
  ext (i | i) <;> rfl
theorem KillKillData.transitionMapImpl {O : ValuationSubring K} (h : KillKillData Ω O) : KillKillData k O := ⟨h.1, fun c => IsScalarTower.algebraMap_apply k Ω K c ▸ h.2 _⟩
end
theorem IntermediateFieldCharZeroCondition.fin (f : IntermediateFieldCharZeroCondition k K) [Algebra.IsAlgebraic k K] : FiniteDimensional k K :=
  have := fg_top_iff.1 f
  Algebra.finite_of_essFiniteType_of_isAlgebraic
theorem valuationBound_24 [Fintype ι] (O : ValuationSubring K) (b : ι → K) (i : ι) : O.valuation (b i) ≤ valueGroupInProof O b :=
  Finset.le_sup (f := fun i => O.valuation (b i)) (Finset.mem_univ i)
section
variable [Fintype ι] (b : ι → K) (O : ValuationSubring K)
theorem oneBound_2 : 1 ≤ ht b O := le_max_left _ _
theorem valuePos_14 : 0 < ht b O := zero_lt_one.trans_le (oneBound_2 b O)
theorem heightBound (i : ι) : O.valuation (b i) ≤ ht b O := (valuationBound_24 O b i).trans (le_max_right _ _)
variable {b O}
theorem heightLogHeight {γ : O.ValueGroup} (h : 1 ≤ γ) (h' : ∀ i, O.valuation (b i) ≤ γ) : ht b O ≤ γ := max_le h (Finset.sup_le fun i _ => h' i)
theorem logHeightBound_2 [Fintype τ] {b' : τ → K} (h : range b ⊆ range b') : ht b O ≤ ht b' O := heightLogHeight (oneBound_2 _ _) fun i => by
  obtain ⟨j, e⟩ := h ⟨i, rfl⟩
  exact e ▸ heightBound b' O j
variable (b O) in
theorem valuationDistinct : ∃ β ∈ insert 1 (range b), β ≠ 0 ∧ O.valuation β = ht b O := by
  obtain ⟨β, m, h⟩ := exists_max_image (insert 1 (range b)) O.valuation ((finite_range b).insert 1) ⟨1, .inl rfl⟩
  have e : O.valuation β = ht b O := le_antisymm (by
    rcases m with rfl | ⟨i, rfl⟩
    exacts [(map_one _).trans_le (oneBound_2 _ _), heightBound b O i]) (heightLogHeight ((map_one _).ge.trans (h 1 (.inl rfl))) fun i => h _ (.inr ⟨i, rfl⟩))
  exact ⟨β, m, O.valuation.pos_iff.1 (e ▸ valuePos_14 b O), e⟩
end
variable [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} {O : ValuationSubring K} {m m' : ℕ} {g g' : K} {γ γ' : O.ValueGroup}
theorem subringInProof_4.fin (h : subringInProof_4 z D) : FiniteDimensional (adjoin k (range z)) K :=
  have := h.tb.isAlgebraic_field
  (IntermediateFieldCharZeroCondition.top _ h.fg).fin
theorem subringInProof_4.totalDegreeEqAeval_2 [CharZero k] (h : subringInProof_4 z D) : Algebra.IsSeparable (adjoin k (range z)) K :=
  have := h.tb.isAlgebraic_field
  have := zeroLocusGt k (adjoin k (range z))
  inferInstance
theorem BoundedByJacobianPower.starIdentity (a : BoundedByJacobianPower D O m g γ) (b : BoundedByJacobianPower D O m' g' γ') : ∃ u : σ → K, (∀ i, u i ∈ O) ∧ O.valuation g ≤ γ * O.valuation (evalInProof D u) ^ m ∧
    O.valuation g' ≤ γ' * O.valuation (evalInProof D u) ^ m' := by
  obtain ⟨u, p, q⟩ := a
  obtain ⟨u', p', q'⟩ := b
  rcases le_total (O.valuation (evalInProof D u)) (O.valuation (evalInProof D u')) with l | l
  exacts [⟨u', p', q.trans (mul_le_mul' le_rfl (pow_le_pow_left' l _)), q'⟩, ⟨u, p, q, q'.trans (mul_le_mul' le_rfl (pow_le_pow_left' l _))⟩]
theorem BoundedByJacobianPower.add (a : BoundedByJacobianPower D O m g γ) (b : BoundedByJacobianPower D O m g' γ) : BoundedByJacobianPower D O m (g + g') γ :=
  (a.starIdentity b).imp fun _ h => ⟨h.1, O.valuation.map_add_le h.2.1 h.2.2⟩
theorem BoundedByJacobianPower.mul (a : BoundedByJacobianPower D O m g γ) (b : BoundedByJacobianPower D O m' g' γ') : BoundedByJacobianPower D O (m + m') (g * g') (γ * γ') :=
  (a.starIdentity b).imp fun _ h => ⟨h.1, by rw [map_mul, pow_add, mul_mul_mul_comm]; exact mul_le_mul' h.2.1 h.2.2⟩
theorem BoundedByJacobianPower.mono (a : BoundedByJacobianPower D O m g γ) (l : γ ≤ γ') : BoundedByJacobianPower D O m g γ' := a.imp fun _ h => ⟨h.1, h.2.trans (mul_le_mul' l le_rfl)⟩
theorem mvPolynomialEqZero_2 : BoundedByJacobianPower D O 0 g γ ↔ O.valuation g ≤ γ := ⟨fun ⟨_, _, h⟩ => by simpa using h, fun h => ⟨0, fun _ => O.zero_mem, by simpa using h⟩⟩
theorem BoundedByJacobianPower.smul (a : BoundedByJacobianPower D O m g γ) (l : O.valuation g' * γ ≤ γ') : BoundedByJacobianPower D O m (g' * g) γ' := by
  simpa using ((mvPolynomialEqZero_2.2 le_rfl).mul a).mono l
theorem BoundedByJacobianPower.pow (a : BoundedByJacobianPower D O m g γ) (n : ℕ) : BoundedByJacobianPower D O (n * m) (g ^ n) (γ ^ n) := by
  induction n with
  | zero => simpa using mvPolynomialEqZero_2.2 (map_one _).le
  | succ n h => simpa only [pow_succ, Nat.succ_mul] using h.mul a
theorem relativeInequalityAtMemProd (s : Finset ι) {m : ι → ℕ} {g : ι → K} {γ : ι → O.ValueGroup} (h : ∀ i ∈ s, BoundedByJacobianPower D O (m i) (g i) (γ i)) :
    BoundedByJacobianPower D O (∑ i ∈ s, m i) (∏ i ∈ s, g i) (∏ i ∈ s, γ i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using mvPolynomialEqZero_2.2 (map_one _).le
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons, Finset.prod_cons]
    exact (h i (Finset.mem_cons_self _ _)).mul (ih fun j l => h j (Finset.mem_cons_of_mem l))
variable (D m γ) in
def submoduleInProof_104 (F : Type) [Field F] [Algebra F K] (o : Over F O) : Submodule F K where
  carrier := {g | BoundedByJacobianPower D O m g γ}
  add_mem' := BoundedByJacobianPower.add
  zero_mem' := ⟨0, fun _ => O.zero_mem, by simp⟩
  smul_mem' c g h := (Algebra.smul_def c g).symm ▸ BoundedByJacobianPower.smul h (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o c)))
section
variable {F : Type} [Field F] [Algebra F K] {o : Over F O} {U U' : Submodule F K}
theorem mulLeSubmodule_2 (a : U ≤ submoduleInProof_104 D m γ F o) (b : U' ≤ submoduleInProof_104 D m' γ' F o) : U * U' ≤ submoduleInProof_104 D (m + m') (γ * γ') F o := mul_le.2 fun _ p _ q => BoundedByJacobianPower.mul (a p) (b q)
theorem powLeSubmodule (a : U ≤ submoduleInProof_104 D m γ F o) (n : ℕ) : U ^ n ≤ submoduleInProof_104 D (n * m) (γ ^ n) F o := by
  induction n with
  | zero => simpa using show (1 : K) ∈ submoduleInProof_104 D 0 1 F o from mvPolynomialEqZero_2.2 (map_one _).le
  | succ n h => simpa only [pow_succ, Nat.succ_mul] using mulLeSubmodule_2 h a
end
variable (D m) in
def submoduleInProof_153 (w : ∀ O : ValuationSubring K, O.ValueGroup) : Submodule k K := ⨅ (O) (h : KillKillData k O), submoduleInProof_104 D m (w O) k h.2
theorem submoduleIff_5 {w : ∀ O : ValuationSubring K, O.ValueGroup} : g ∈ submoduleInProof_153 D m w ↔ TwoFamGenSymData D m w g := by
  simp only [submoduleInProof_153, Submodule.mem_iInf]; rfl
section
variable {R L κ I : Type} [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Algebra k L] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Fintype I] [DecidableEq I]
  {t : τ → Ω} {y : κ → R} {j : I → R →ₐ[Ω] L} {c c' l l' : ℕ} {b : Fin l → Ω} {b' : Fin l' → Ω} {f : L}
variable (k t y j m c b) in
def submoduleInProof_318 : Submodule k L := ⨅ (D) (_ : subringInProof_4 (k := k) (Z t y j) D), submoduleInProof_153 D m fun O => ht (algebraMap Ω L ∘ b) O ^ c
theorem submoduleIffValuationCondition : f ∈ submoduleInProof_318 k m t y j c b ↔ ValuationCondition k t y j m c b f := by
  simp only [submoduleInProof_318, Submodule.mem_iInf, submoduleIff_5]; rfl
theorem ValuationCondition.mono (h : ValuationCondition k t y j m c b f) (p : c ≤ c') (q : range b ⊆ range b') : ValuationCondition k t y j m c' b' f := fun D a O o =>
  (h D a O o).mono ((pow_le_pow_left' (logHeightBound_2 (by rw [range_comp, range_comp]; exact image_mono q)) _).trans (pow_le_pow_right₀ (oneBound_2 _ _) p))
end
theorem subringInProof_4.algebraMapIdentity [CharZero k] [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K] [Fintype τ] [DecidableEq τ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : σ → K}
    {D' : τ ⊕ σ → Derivation k K K} (a : subringInProof_4 t D₀) (b : subringInProof_4 (Sum.elim (algebraMap Ω K ∘ t) y) D') (c : Ω) :
    (∀ i, D' (.inl i) (algebraMap Ω K c) = algebraMap Ω K (D₀ i c)) ∧ ∀ i, D' (.inr i) (algebraMap Ω K c) = 0 := by
  have := a.totalDegreeEqAeval_2
  have h := fun i => differentialEqAevalAeval a.dual (IsScalarTower.toAlgHom k Ω K) (D' i) c
  have e : ∀ i j, D' i (algebraMap Ω K (t j)) = if i = .inl j then 1 else 0 := fun i j => b.dual i (.inl j)
  exact ⟨fun i => (h _).trans (by simp [e]), fun i => (h _).trans (by simp [e])⟩
theorem aevalIdentity_58 [Finite ι] (x : ι → K) : (aevalIdentity_2 k x).FG := fg_span (finite_range x)
theorem fgSpanSingletonAevalIdentity [Finite ι] (d : σ → K → K) (x : ι → K) (θ : K) (a w : ℕ) : (submoduleAddSubmonoid k d x θ a w).FG :=
  ((fg_span_singleton _).mul ((aevalIdentity_58 _).pow _)).mul ((aevalIdentity_58 _).pow _)
end UniformBounds
