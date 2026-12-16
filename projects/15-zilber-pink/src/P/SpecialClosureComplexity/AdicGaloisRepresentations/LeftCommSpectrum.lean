import P.SpecialClosureComplexity.AdicGaloisRepresentations.ArtinLSeries
import P.SpecialClosureComplexity.AdicRootDecompositions.Submonoid

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations.B
open Matrix NumberField Module L AdicIndexBounds.NormNatCastEqOneIffPadicTheory
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast PushLamCondition canonicalHeights_3 EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (Val matrixInProof_25 valuationSubringInProof subIffIdeal)
open InvariantKernel (matrixInProof_8)
section
variable {X a b : ℝ} {e f : ℕ} (x : 2 ≤ X)
include x
theorem addLePow_6 (p : a ≤ X ^ e) (q : b ≤ X ^ f) : a + b ≤ X ^ (e + f + 1) := by
  have := pow_le_pow_right₀ (one_le_two.trans x) (Nat.le_add_right e f)
  have := pow_le_pow_right₀ (one_le_two.trans x) (Nat.le_add_left f e)
  rw [pow_succ]; nlinarith [pow_pos (two_pos.trans_le x) (e + f)]
theorem powAddMulLeMul (p : a ≤ X ^ e) (q : b ≤ X ^ f) (o : 0 ≤ b := by positivity) : a * b ≤ X ^ (e + f) :=
  pow_add X e f ▸ mul_le_mul p q o (pow_pos (two_pos.trans_le x) e).le
theorem powBoundInProof_41 (c : ℕ) : (c : ℝ) ≤ X ^ c := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ two_pos.le x c)
omit x in
theorem powMulPowLePowLeft (p : a ≤ X ^ e) (k : ℕ) (o : 0 ≤ a := by positivity) : a ^ k ≤ X ^ (e * k) := pow_mul X e k ▸ pow_le_pow_left₀ o p k
end
theorem indexDistinct_2 {G β : Type} [Group G] [Finite β] (H : Subgroup G) (f : G → β) (h : ∀ a b, f a = f b → a⁻¹ * b ∈ H) :
    H.index ≠ 0 ∧ H.index ≤ Nat.card β := by
  have i : Function.Injective fun q : G ⧸ H => f q.out := fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']; exact QuotientGroup.eq.2 (h _ _ e)
  have := Finite.of_injective _ i
  exact ⟨Subgroup.index_ne_zero_of_finite, Nat.card_le_card_of_injective _ i⟩
theorem cardEqPow_6 (n N : ℕ) : Nat.card (FlipCondition n (ZMod N)) = N ^ n ^ 2 := (Nat.card_congr of.symm).trans (by simp [Nat.card_fun, ← pow_mul, pow_two])
theorem existsBddAboveSSupMem {α : Type} {S : Set α} (f : α → ℕ) {n : ℕ} (h : ∀ a, f a ≤ n) (o : S.Nonempty) : ∃ a ∈ S, ∀ b ∈ S, f b ≤ f a :=
  have b : BddAbove (f '' S) := ⟨n, by rintro _ ⟨a, -, rfl⟩; exact h a⟩
  let ⟨a, p, e⟩ := Nat.sSup_mem (o.image f) b; ⟨a, p, fun c q => (le_csSup b ⟨c, q, rfl⟩).trans_eq e.symm⟩
theorem subalgebraIffIdeal {n N : ℕ} (o : 0 < N) {A B : FlipCondition n ℤ} :
    expSym N A B ↔ ∀ (l : ℕ) [Fact l.Prime], MvPolynomialCardCondition_2 ‖(N : ℚ_[l])‖ (canonicalHeights_3 (l := l) (isAlgebraicIff A) - canonicalHeights_3 (isAlgebraicIff B)) := by
  have e : ∀ (l : ℕ) [Fact l.Prime], canonicalHeights_3 (l := l) (isAlgebraicIff A) - canonicalHeights_3 (isAlgebraicIff B) = (isAlgebraicIff (A - B)).map (Rat.castHom _) := fun l _ =>
    Matrix.ext fun i j => by simp [canonicalHeights_3, isAlgebraicIff]
  have := matrixIff_3 (A := isAlgebraicIff (A - B)) N (by positivity) (r := fun l => ‖(N : ℚ_[l])‖) fun l => by simp
  refine ⟨fun h l p => ?_, fun h i j => ?_⟩
  · choose c h using h
    rw [e]; exact this.2 ⟨of c, Matrix.ext fun i j => by simp [isAlgebraicIff, h]⟩ ⟨l, p.out⟩
  · obtain ⟨c, h⟩ := this.1 fun l => by rw [← e]; exact h l
    exact ⟨c i j, by exact_mod_cast (show (N : ℚ) * (c i j : ℚ) = ((A - B) i j : ℤ) from congrFun₂ h i j).symm⟩
theorem matrixIff_2 {k : snocLast} {σ : valuationSubringArithmeticAction} : σ ∈ matrixInProof_61 k ↔ ∀ a ∈ k, σ a = a := mem_fixingSubgroup_iff _
theorem matrixBound_23 {k k' : snocLast} (h : k ≤ k') : matrixInProof_61 k' ≤ matrixInProof_61 k := fixingSubgroup_antitone _ _ h
theorem existsNumberFieldFinrank (k : snocLast) [FiniteDimensional ℚ k] : NumberField k := ⟨⟩
section
variable {k : snocLast} {A B : Subgroup (matrixInProof_61 k)} {r r' : ℕ}
def submoduleInProof_28 (A : Subgroup (matrixInProof_61 k)) : Prop := ∃ k' : snocLast, FiniteDimensional ℚ k' ∧ ∀ σ : matrixInProof_61 k, σ.1 ∈ matrixInProof_61 k' → σ ∈ A
def PrimeAlgebraicNumbersCondition (r : ℕ) (A : Subgroup (matrixInProof_61 k)) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) (σ : matrixInProof_61 k), q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → SiegelModularVarieties.GaloisOrbitLemmas.IsAlgebraicValuationCondition O σ.1 → σ ∈ A
theorem submoduleInProof_28.degreeOfLeN (a : submoduleInProof_28 A) (b : submoduleInProof_28 B) : submoduleInProof_28 (A ⊓ B) := by
  obtain ⟨⟨k₁, _, a⟩, k₂, _, b⟩ := And.intro a b
  exact ⟨k₁ ⊔ k₂, inferInstance, fun σ h => ⟨a σ (matrixBound_23 le_sup_left h), b σ (matrixBound_23 le_sup_right h)⟩⟩
theorem submoduleInProof_28.mono (a : submoduleInProof_28 A) (h : A ≤ B) : submoduleInProof_28 B := a.imp fun _ a => ⟨a.1, fun σ b => h (a.2 σ b)⟩
theorem PrimeAlgebraicNumbersCondition.mono (a : PrimeAlgebraicNumbersCondition r A) (h : A ≤ B) (d : r ∣ r') : PrimeAlgebraicNumbersCondition r' B := fun q O σ p n v i => h (a q O σ p (mt (·.trans d) n) v i)
theorem finiteDimensionalMatrix {N : Subgroup valuationSubringArithmeticAction} (a : ValuationSubringIdealCondition r N) (d : r ∣ r') : ValuationSubringIdealCondition r' N := fun q O σ p n => a q O σ p (mt (·.trans d) n)
theorem matrixPos_5 (fullCondition_65 : NumberFieldMatrixCondition) (k : snocLast) [FiniteDimensional ℚ k] : ∃ r, 0 < r ∧ ValuationSubringIdealCondition r (matrixInProof_61 k) :=
  have := existsNumberFieldFinrank k; ⟨_, Int.natAbs_pos.2 (discr_ne_zero k), (fullCondition_65 k).2⟩
theorem submoduleInProof_28.comapDistinct (fullCondition_65 : NumberFieldMatrixCondition) (a : submoduleInProof_28 A) : A.index ≠ 0 := by
  obtain ⟨k', _, a⟩ := a
  have := existsNumberFieldFinrank k'
  have : (matrixInProof_61 k').FiniteIndex := ⟨(fullCondition_65 k').1 ▸ finrank_pos.ne'⟩
  exact (Subgroup.finiteIndex_of_le (H := (matrixInProof_61 k').subgroupOf (matrixInProof_61 k)) a).index_ne_zero
theorem surjectiveIffValuation (chartAtEqFderiv : SubmoduleFiniteDimensionalCondition) (fullCondition_65 : NumberFieldMatrixCondition) : ∃ c : ℕ, ∀ (k : snocLast) [FiniteDimensional ℚ k] (A : Subgroup (matrixInProof_61 k)) (τ : matrixInProof_61 k) (r : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → submoduleInProof_28 A → ValuationSubringIdealCondition r (matrixInProof_61 k) → PrimeAlgebraicNumbersCondition r A → ∃ (p : ℕ) (v : MatrixSubmoduleArithmeticAction p), ∃ g ∈ A, ToMonoidHomUnderTheory.affineHeightIdeal v ∧ ¬ p ∣ r ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 2) ^ c := chartAtEqFderiv.imp fun c h k _ A τ r n tendstoGtAtTop ⟨k', _, o⟩ u u' => by
  have := existsNumberFieldFinrank k
  obtain ⟨p, v, a, b, -, ⟨g, d, e⟩, f⟩ := h (A.map (matrixInProof_61 k).subtype) τ r ∅ ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, matrixBound_23 le_sup_left m⟩, o _ (matrixBound_23 le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) tendstoGtAtTop
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, (eq_inv_mul_iff_mul_eq.1 e).symm, by simpa [Subgroup.index_map_subtype, (fullCondition_65 k).1] using f⟩
end
section
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {k : snocLast} {y : MatrixMvPolynomialCondition D.n ℝ} (R : PrimeMatrixLimTopData C k y) {M N : ℕ} {σ τ s : matrixInProof_61 k}
theorem isNonarchimedeanFactorial (l : ℕ) [Fact l.Prime] (σ : matrixInProof_61 k) : adjugateMatrix D.L (R.ϱ l σ) := (R.ex σ).elim fun u h => (R.lim σ u h l).1
variable {R}
theorem matrixOnePos (h : R.addSubgroupLam N σ τ) (a b : matrixInProof_61 k) : R.addSubgroupLam N (a * σ * b) (a * τ * b) := fun l _ => by
  have := (matrixInProof_25.mul (v := subIffIdeal l) (isNonarchimedeanFactorial R l a).2.1 (h l) one_pos.le (norm_nonneg _)).mul (isNonarchimedeanFactorial R l b).2.1 (by positivity) one_pos.le
  rwa [one_mul, mul_one, mul_sub, sub_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at this
theorem negSubSubAddSubCancel (h : R.addSubgroupLam N σ τ) : R.addSubgroupLam N τ σ := fun l _ => neg_sub (R.ϱ l σ) _ ▸ matrixInProof_212 (v := subIffIdeal l) (h l)
theorem subAddSubCancelMatrix (h : R.addSubgroupLam N σ τ) (h' : R.addSubgroupLam N τ s) : R.addSubgroupLam N σ s := fun l _ =>
  sub_add_sub_cancel (R.ϱ l σ) (R.ϱ l τ) _ ▸ matrixInProof_25.add (v := subIffIdeal l) (h l) (h' l)
variable (R) in
def K (N : ℕ) : Subgroup (matrixInProof_61 k) where
  carrier := {σ | R.addSubgroupLam N σ 1}
  one_mem' l _ i j := by simp
  mul_mem' {a b} p q := subAddSubCancelMatrix (by simpa using matrixOnePos p 1 b) q
  inv_mem' {a} p := negSubSubAddSubCancel (by simpa using matrixOnePos p a⁻¹ 1)
instance : (K R N).Normal := ⟨fun a p g => show R.addSubgroupLam _ _ 1 by simpa using matrixOnePos p g g⁻¹⟩
theorem mulIff_12 : R.addSubgroupLam N σ τ ↔ τ⁻¹ * σ ∈ K R N :=
  ⟨fun h => show R.addSubgroupLam _ _ 1 by simpa using matrixOnePos h τ⁻¹ 1, fun h => by simpa using matrixOnePos h τ 1⟩
theorem monotoneLe_2 (h : M ∣ N) : K R N ≤ K R M := fun _ a l _ i j => (a l i j).trans (normBoundInProof_16 h)
theorem primeAbel {l j : ℕ} [Fact l.Prime] (h : σ ∈ K R (l ^ j)) : MvPolynomialCardCondition_2 (‖(l : ℚ_[l])‖ ^ j) (R.ϱ l σ - 1) := by simpa using h l
theorem isOpenMemTarget {n l : ℕ} [Fact l.Prime] {r : ℝ} {X Y A B : FlipCondition n ℚ_[l]} (p : MvPolynomialCardCondition_2 r (X - A)) (q : MvPolynomialCardCondition_2 r (Y - B)) : MvPolynomialCardCondition_2 r (X - Y) ↔ MvPolynomialCardCondition_2 r (A - B) :=
  ⟨fun h => (by abel : -(X - A) + (X - Y) + (Y - B) = A - B) ▸ (matrixInProof_25.add (v := subIffIdeal l) (matrixInProof_212 p) h).add q, fun h =>
    (by abel : X - A + (A - B) + -(Y - B) = X - Y) ▸ (matrixInProof_25.add (v := subIffIdeal l) p h).add (matrixInProof_212 q)⟩
theorem expSymIff (o : 0 < N) {u} (h : C.SrcTgtCoreConditionToRData σ.1 y y u) : σ ∈ K R N ↔ expSym N (u N) 1 := (forall₂_congr fun (l : ℕ) (_ : Fact l.Prime) => by
  exact isOpenMemTarget ((R.lim σ u h l).2 N o) fun i j => by simp [canonicalHeights_3, isAlgebraicIff, one_apply]).trans (subalgebraIffIdeal o).symm
variable (R)
theorem indexDistinct (o : 0 < N) : (K R N).index ≠ 0 ∧ (K R N).index ≤ N ^ D.n ^ 2 := by
  choose u h using R.ex
  have : NeZero N := ⟨o.ne'⟩
  exact cardEqPow_6 D.n N ▸ indexDistinct_2 _ (fun σ => (u σ N).map Int.cast) fun a b e => mulIff_12.1 fun l _ =>
    (isOpenMemTarget ((R.lim b _ (h b) l).2 N o) ((R.lim a _ (h a) l).2 N o)).2 ((subalgebraIffIdeal o).1 (fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)) l)
theorem submoduleInProof_221 (o : 0 < N) : submoduleInProof_28 (K R N) := (R.idealMembership_2 N o).imp fun _ a => ⟨a.1, fun σ m => (a.2 σ m).elim fun _ b => (expSymIff o b.1).2 b.2⟩
end
section
variable {n : ℕ} {F : Type} [Field F]
theorem distBound_6 {A : Type} [Ring A] {ε a b c d : A} (e : ε * ε = ε) (p : Commute ε a) (q : Commute ε c) :
    (ε * a + (1 - ε) * c) * (ε * b + (1 - ε) * d) = ε * (a * b) + (1 - ε) * (c * d) := by
  have r : ∀ x, ε * (ε * x) = ε * x := fun x => by rw [← mul_assoc, e]
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_assoc, ← p.left_comm, ← q.left_comm, r]; abel
theorem addIdentity_508 {A : Type} [Ring A] {ε a : A} (e : ε * ε = ε) (p : Commute ε a) (b : A) :
    (ε * a + (1 - ε)) * (ε * b + (1 - ε)) = ε * (a * b) + (1 - ε) := by
  simpa only [mul_one] using distBound_6 (b := b) (d := 1) e p (Commute.one_right ε)
theorem aevalIdentity_47 {F' : Type} [Field F'] (i : F →+* F') (A : FlipCondition n F) (P : Polynomial F) :
    (Polynomial.aeval A P).map i = Polynomial.aeval (A.map i) (P.map i) :=
  Polynomial.map_aeval_eq_aeval_map (ψ := i.mapMatrix) (RingHom.ext fun x => Matrix.ext fun a b => by
    simp [algebraMap_matrix_apply, apply_ite i]) P A
theorem kMembership {F' : Type} [Field F'] (i : F →+* F') {A x : FlipCondition n F} (h : x ∈ Algebra.adjoin F {A}) : x.map i ∈ Algebra.adjoin F' {A.map i} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h ⊢
  obtain ⟨P, rfl⟩ := h
  exact ⟨_, (aevalIdentity_47 i A P).symm⟩
theorem canonicalHeightsEqMatrix {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (A : FlipCondition n ℚ) : (canonicalHeights_3 A).map i = matrixInProof_8 A := Matrix.ext fun _ _ => map_ratCast i _
variable {ε g : FlipCondition n ℂ}
theorem spectrumLeN (g : FlipCondition n ℂ) : mvPolynomialXCharpoly g ≤ n := by
  classical
  rw [mvPolynomialXCharpoly, show spectrum ℂ g = ↑g.charpoly.roots.toFinset from Set.ext fun x => by
    simp [mem_spectrum_iff_isRoot_charpoly, g.charpoly_monic.ne_zero], Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by simp))
theorem powEqAdd_9 (e : ε * ε = ε) (c : Commute ε g) (u : IsUnit g) (t : CharZeroModelCondition_2 g) {m : ℕ} (o : 0 < m) :
    mvPolynomialXCharpoly (ε * g ^ m + (1 - ε)) = mvPolynomialXCharpoly (ε * g + (1 - ε)) := by
  have p : ∀ m : ℕ, ε * g ^ m + (1 - ε) = (ε * g + (1 - ε)) ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m h => rw [pow_succ', pow_succ', ← h, addIdentity_508 e c]
  have s : ∀ μ ∈ spectrum ℂ (ε * g + (1 - ε)), ∃ z ∈ Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ g}, z.1 = μ := fun μ a => by
    obtain rfl | d := eq_or_ne μ 1
    · exact ⟨1, one_mem _, rfl⟩
    have : μ ∈ spectrum ℂ g := fun b => a <| by
      have k := (Algebra.commutes μ ε).symm
      have := distBound_6 (b := algebraMap ℂ _ μ - 1) (d := algebraMap ℂ _ μ - g) e (Commute.sub_right k c) (Commute.sub_right k (.one_right ε))
      rw [show ε * (algebraMap ℂ _ μ - g) + (1 - ε) * (algebraMap ℂ _ μ - 1) = algebraMap ℂ _ μ - (ε * g + (1 - ε)) by noncomm_ring,
        show algebraMap ℂ (FlipCondition n ℂ) μ - 1 = algebraMap ℂ _ (μ - 1) by simp, Algebra.commutes (μ - 1), ← add_mul, add_sub_cancel, one_mul] at this
      have w := (isUnit_iff_isUnit_det _).1 (this ▸ IsUnit.mul b ((sub_ne_zero.2 d).isUnit.map _))
      rw [det_mul] at w
      exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left w)
    exact ⟨.mk0 μ (spectrum.ne_zero_of_mem_of_unit (a := u.unit) this), Subgroup.subset_closure this, rfl⟩
  rw [p, mvPolynomialXCharpoly, spectrum.map_pow_of_pos _ o]
  refine Set.InjOn.ncard_image fun μ a ν b h => ?_
  obtain ⟨⟨z, a', rfl⟩, w, b', rfl⟩ := And.intro (s μ a) (s ν b)
  exact congrArg Units.val (div_eq_one.1 (t _ (div_mem a' b') (isOfFinOrder_iff_pow_eq_one.2 ⟨m, o, by
    rw [div_pow, div_eq_one]; exact Units.ext h⟩)))
theorem addIdentity_499 {W A B : FlipCondition n ℂ} (u : IsUnit W) (c : Commute ε W) (h : W * A = B * W) : mvPolynomialXCharpoly (ε * B + (1 - ε)) = mvPolynomialXCharpoly (ε * A + (1 - ε)) := by
  obtain ⟨W, rfl⟩ := u
  rw [mvPolynomialXCharpoly, mvPolynomialXCharpoly, ← spectrum.units_conjugate (u := W) (a := ε * A + _), (W.mul_inv_eq_iff_eq_mul (c := ε * B + (1 - ε))).2]
  rw [mul_add, add_mul, mul_assoc, ← h, c.left_comm, mul_sub, sub_mul, c.eq, mul_one, one_mul]
open MvPolynomial in
theorem addBound_120 (h : MvPolynomialCharZeroCondition) (ε : FlipCondition n ℂ) : ∃ d, ∀ g : FlipCondition n ℂ, ∃ Q : MvPolynomial (Fin n × Fin n) ℂ, Q.totalDegree ≤ d ∧
    eval (fun a => g a.1 a.2) Q ≠ 0 ∧ ∀ g' : FlipCondition n ℂ, eval (fun a => g' a.1 a.2) Q ≠ 0 → mvPolynomialXCharpoly (ε * g + (1 - ε)) ≤ mvPolynomialXCharpoly (ε * g' + (1 - ε)) := by
  choose 𝒬 q using h n
  choose s s1 s2 using fun m => (Submodule.fg_span_iff_fg_span_finset_subset (𝒬 m)).1 (IsNoetherian.noetherian (Ideal.span (𝒬 m)))
  let f : MvPolynomial (Fin n × Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n × Fin n) ℂ :=
    aeval fun a => ∑ j, C (ε a.1 j) * X (j, a.2) + C ((1 - ε) a.1 a.2)
  have e : ∀ (g : FlipCondition n ℂ) Q, eval (fun a => g a.1 a.2) (f Q) = aeval (fun a => (ε * g + (1 - ε)) a.1 a.2) Q := fun g Q =>
    (comp_aeval_apply _ ((aeval fun a : _ × _ => g a.1 a.2).restrictScalars ℤ) Q).trans (by simp [mul_apply])
  refine ⟨(Finset.range n).sup fun m => (s m).sup fun Q => (f Q).totalDegree, fun g => ?_⟩
  obtain o | ⟨m, o⟩ := (mvPolynomialXCharpoly (ε * g + (1 - ε))).eq_zero_or_eq_succ_pred.imp_right fun a => Exists.intro (p := fun m => _ = Nat.succ m) _ a
  · exact ⟨1, by simp, by simp, fun _ _ => o ▸ Nat.zero_le _⟩
  obtain ⟨Q, a, b⟩ : ∃ Q ∈ s m, aeval (fun a => (ε * g + (1 - ε)) a.1 a.2) Q ≠ 0 := by
    by_contra! c
    exact absurd ((q m ℂ _).2 fun Q a => (Submodule.span_le (p := RingHom.ker (aeval _))).2 c ((s2 m).le (Submodule.subset_span a)))
      (not_le.2 (m.lt_succ_self.trans_eq o.symm))
  exact ⟨f Q, Finset.le_sup_of_le (Finset.mem_range.2 (o.ge.trans (spectrumLeN _))) (Finset.le_sup (f := fun Q => (f Q).totalDegree) a), e g Q ▸ b,
    fun g' c => o.le.trans (not_le.1 fun d => c ((e g' Q).trans ((q m ℂ _).1 d Q (s1 m a))))⟩
end
section
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {k : snocLast} {y : MatrixMvPolynomialCondition D.n ℝ} {R : PrimeMatrixLimTopData C k y} {σ : matrixInProof_61 k} {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) {ε : FlipCondition D.n ℂ}
theorem adjoinMembership_8 (log : EncArrCondition) (h : σ ∈ K R (l ^ 2)) {a} (p : submoduleInProof_23 D.L (R.ϱ l σ) a) : R.ϱ l σ ∈ Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] a} :=
  ((log _ _ l _ ⟨_, D.mem⟩ (isNonarchimedeanFactorial R l σ)).2 a p).2.2 fun a b => (primeAbel h a b).trans_lt (by
    rw [← Padic.norm_p]; exact pow_lt_self_of_lt_one₀ (valuePos_17 (Fact.out : l.Prime).pos) Padic.norm_p_lt_one one_lt_two)
theorem commuteInProof_34 (log : EncArrCondition) (h : σ ∈ K R (l ^ 2)) (e : SubgroupCondition D ε) : Commute ε ((R.ϱ l σ).map i) :=
  (log _ _ l _ ⟨_, D.mem⟩ (isNonarchimedeanFactorial R l σ)).1.elim fun _ p =>
    Algebra.commute_of_mem_adjoin_singleton_of_commute (kMembership i (adjoinMembership_8 log h p)) (by rw [algebraMapIdentity_2]; exact e.2.1 _)
theorem powIdentity_72 (oneLtValuation : NumberFieldMvPolynomialCondition_2) (log : EncArrCondition) (h : σ ∈ K R (l ^ 2)) (e : SubgroupCondition D ε) {m : ℕ} (o : 0 < m) :
    normedFieldEqNorm i ε (R.ϱ l (σ ^ m)) = normedFieldEqNorm i ε (R.ϱ l σ) := by
  rw [normedFieldEqNorm, map_pow, Matrix.map_pow]
  exact powEqAdd_9 e.1 (commuteInProof_34 i log h e) ((isNonarchimedeanFactorial R l σ).1.1.map i.mapMatrix) ((oneLtValuation _).1 l i _ (primeAbel h)) o
theorem commuteMatrix_3 {W : FlipCondition D.n ℚ_[l]} (h : ProjectiveVarietiesCondition_3 D W) : ∀ ω ∈ PureShimura.W.TrdegOverCondition_2 D, Commute (matrixInProof_8 ω) (W.map i) := fun ω a => by
  rw [← canonicalHeightsEqMatrix i]; exact Commute.map (h ω a).symm i.mapMatrix
theorem commuteInProof_47 (fullCondition_66 : CenLieCondition) {W : FlipCondition D.n ℚ_[l]} (h : ProjectiveVarietiesCondition_3 D W) (e : SubgroupCondition D ε) : Commute ε (W.map i) := by
  obtain ⟨s, a, -, b, -⟩ := (fullCondition_66 D).2
  exact Commute.span_left (by rintro _ ⟨ω, c, rfl⟩; exact commuteMatrix_3 i h ω c) ε (b.le (Submodule.subset_span ((a ε).2 e)))
theorem powEqMatrix_2 (fullCondition_66 : CenLieCondition) {W : FlipCondition D.n ℚ_[l]} {δ : FlipCondition D.n ℚ} {c e : ℕ} (u : adjugateMatrix D.L W) (h : ProjectiveVarietiesCondition_3 D W) (p : W * canonicalHeights_3 δ ^ e = R.ϱ l σ ^ c * W)
    (q : SubgroupCondition D ε) (j : ℕ) : normedFieldEqNorm i ε (R.ϱ l (σ ^ (c * j))) = mvPolynomialXCharpoly (ε * matrixInProof_8 δ ^ (e * j) + (1 - ε)) :=
  addIdentity_499 (u.1.1.map i.mapMatrix) (commuteInProof_47 i fullCondition_66 h q) (by
    rw [← canonicalHeightsEqMatrix i, ← Matrix.map_pow, map_pow, pow_mul, pow_mul]; exact ((SemiconjBy.pow_right p j).map i.mapMatrix).eq)
end
theorem polynomialIdentity_2 (natDegreeBound : PrimeMatrixCondition_6) (ne : MvPolynomialCharZeroCondition) (oneLtValuation : NumberFieldMvPolynomialCondition_2) (log : EncArrCondition) (fullCondition_66 : CenLieCondition) (D : Dt) (l : ℕ) [Fact l.Prime] : ∃ c : ℕ,
    ∀ {C : D.BaseBaseIsAlgebraicYData} {k y} (R : PrimeMatrixLimTopData C k y) (i : ℚ_[l] →+* ℂ) (G G₂ : Subgroup (matrixInProof_61 k)), ∀ g₀ ∈ G, G ≤ K R (l ^ 2) → G₂ ≤ G →
      (∀ g ∈ G, ∀ x ∈ G₂, g * x * g⁻¹ ∈ G₂) → G₂.index ≠ 0 → ∃ g₁ ∈ G₂, ∃ N ≤ G₂, ∃ j, (∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧
        N.index ≤ c * G₂.index ∧ G₂ ⊓ K R (l ^ j) ≤ N ∧
        ∀ g ∈ N, ∀ ε, SubgroupCondition D ε → ∀ τ ∈ K R (l ^ 2), normedFieldEqNorm i ε (R.ϱ l τ) ≤ normedFieldEqNorm i ε (R.ϱ l (g₀ * g₁ * g)) := by
  obtain ⟨s, a, -⟩ := (fullCondition_66 D).2
  choose d Q q1Impl q2Impl q3Impl using addBound_120 (n := D.n) ne
  refine (natDegreeBound (Fin D.n) l (s.sup d) s.card).imp fun c h C k y R i G G₂ g₀ m p p' nm ixImpl => ?_
  have t : ∀ ε : s, ∃ g : G, ∀ τ ∈ K R (l ^ 2), normedFieldEqNorm i ε (R.ϱ l τ) ≤ normedFieldEqNorm i ε (R.ϱ l g) := fun ε => by
    obtain ⟨τ, u, v⟩ := existsBddAboveSSupMem (S := K R (l ^ 2)) (fun τ => normedFieldEqNorm i ε (R.ϱ l τ)) (fun _ => spectrumLeN _) ⟨1, one_mem _⟩
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ixImpl τ
    exact ⟨⟨_, p' w⟩, fun τ' b => (v τ' b).trans (powIdentity_72 i oneLtValuation log u ((a ε).1 ε.2) o).ge⟩
  choose g t using t
  have : G₂.FiniteIndex := ⟨ixImpl⟩
  obtain ⟨g₁, a1, N, e, a2, a3, -, ackBound_2, e0, ackBound_3, a7⟩ := h G ((R.ϱ l).comp G.subtype) i
    (fun j => Q (s.equivFin.symm j) ((R.ϱ l (g (s.equivFin.symm j))).map i)) (G₂.subgroupOf G) ⟨g₀, m⟩ (fun g => primeAbel (p g.2))
    ⟨fun x b g => nm g g.2 x b⟩ Subgroup.FiniteIndex.index_ne_zero fun j => ⟨(q1Impl _ _).trans (Finset.le_sup (s.equivFin.symm j).2), g (s.equivFin.symm j), q2Impl _ ((R.ϱ l (g (s.equivFin.symm j))).map i)⟩
  obtain ⟨j, w⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, a1, N.map G.subtype, ?_, j, ?_, ?_, fun x b => ⟨⟨x, p' b.1⟩, ackBound_3 _ b.1 fun u v => (primeAbel b.2 u v).trans_lt w, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact a3 b
  · rintro g b _ ⟨x, b', rfl⟩; exact ⟨_, a2.1 x b' ⟨g, b⟩, rfl⟩
  · rw [Subgroup.index_map_subtype, ← Subgroup.relIndex_mul_index a3, ← Subgroup.relIndex_mul_index p', mul_assoc]
    exact Nat.mul_le_mul_right _ ackBound_2
  · rintro _ ⟨x, b, rfl⟩ ε f τ u
    have := a7 x b (s.equivFin ⟨ε, (a ε).2 f⟩)
    simp only [Equiv.symm_apply_apply] at this
    exact (t ⟨ε, (a ε).2 f⟩ τ u).trans (q3Impl ε ((R.ϱ l (g ⟨ε, (a ε).2 f⟩)).map i) ((R.ϱ l (g₀ * g₁ * x)).map i) this)
end PureShimura.GaloisRepresentations.B
