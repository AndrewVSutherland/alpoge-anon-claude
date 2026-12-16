import P.SpecialClosureComplexity.AdicGaloisRepresentations.MinpolySeparable
import P.SpecialClosureComplexity.AdicGaloisRepresentations.BaseThreePos

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.SpecialClosureComplexity PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.Top.U Module Filter Topology PureShimura.AdelicGaloisAction
open PureShimura.E.IsRegularIsAdicCompleteCondition hiding algebraMapIdentity_2 mapMatrixIdentity
open scoped PureShimura.E.IsRegularIsAdicCompleteCondition
open E (snocLast DualCondition subringInProof_13 canonicalHeights_3)
variable {l : ℕ} [Fact l.Prime] {n m r : ℕ} {L : LieLattice n}
abbrev isHomogeneousDvdCastRingHom (l : ℕ) [Fact l.Prime] (A : PrimrecConstCondition m n ℤ) : PrimrecConstCondition m n ℚ_[l] := A.map Int.cast
def ExpCondition_3 (x : ℕ → PrimrecConstCondition m n ℤ) (a : PrimrecConstCondition m n ℚ_[l]) : Prop := Tendsto (fun j => isHomogeneousDvdCastRingHom l (x j)) atTop (𝓝 a)
theorem mvPolynomialPolynomial (j : ℕ) : 0 < l ^ j := pow_pos (Fact.out : l.Prime).pos j
theorem mulIdentity_413 (A : PrimrecConstCondition m n ℤ) (B : PrimrecConstCondition n r ℤ) : isHomogeneousDvdCastRingHom l (A * B) = isHomogeneousDvdCastRingHom l A * isHomogeneousDvdCastRingHom l B := Matrix.map_mul (f := Int.castRingHom ℚ_[l])
theorem oneIdentity_30 : isHomogeneousDvdCastRingHom l (1 : FlipCondition n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem mvPolynomialCast (A : PrimrecConstCondition m n ℤ) : mvPolynomialInProof_5 ℚ_[l] (A.map (Int.cast : ℤ → ℚ)) = isHomogeneousDvdCastRingHom l A := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem normLeOneInProof_24 (A : PrimrecConstCondition m n ℤ) (i j) : ‖isHomogeneousDvdCastRingHom l A i j‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one _ _
theorem expSymIffNorm {j : ℕ} {A B : PrimrecConstCondition m n ℤ} : expSym (l ^ j) A B ↔ ∀ p q, ‖(isHomogeneousDvdCastRingHom l A - isHomogeneousDvdCastRingHom l B) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  forall₂_congr fun p q => by
    rw [show (isHomogeneousDvdCastRingHom l A - isHomogeneousDvdCastRingHom l B) p q = ((A - B) p q : ℤ) from (Int.cast_sub _ _).symm, Nat.cast_pow]
    refine ⟨fun ⟨c, e⟩ => ?_, natDegreeBound⟩
    rw [e, Int.cast_mul, norm_mul, Int.cast_pow, norm_pow, Int.cast_natCast]
    exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_intCast_le_one _ _)
variable {x x' : ℕ → PrimrecConstCondition m n ℤ} {a b : PrimrecConstCondition m n ℚ_[l]}
theorem existsNeZeroInjective {f : ℕ → PrimrecConstCondition m n ℚ_[l]} (h : Tendsto f atTop (𝓝 a)) (p q) : Tendsto (fun j => f j p q) atTop (𝓝 (a p q)) :=
  tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) q
theorem transcendentalAlgebraMap {K : Type} [NormedField K] {f : ℕ → PrimrecConstCondition m n K} {g : ℕ → PrimrecConstCondition n r K} {a : PrimrecConstCondition m n K} {b : PrimrecConstCondition n r K} (h : Tendsto f atTop (𝓝 a))
    (h' : Tendsto g atTop (𝓝 b)) : Tendsto (fun j => f j * g j) atTop (𝓝 (a * b)) :=
  tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => by
    simp only [Matrix.mul_apply]
    exact tendsto_finset_sum _ fun i _ =>
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) i).mul (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h' i) q)
theorem tendstoGtAtTop_104 {K : Type} [NormedField K] {f : ℕ → PrimrecConstCondition m n K} {a : PrimrecConstCondition m n K} (h : Tendsto f atTop (𝓝 a)) (v : MatrixMvPolynomialCondition n K) :
    Tendsto (fun j => f j *ᵥ v) atTop (𝓝 (a *ᵥ v)) :=
  tendsto_pi_nhds.2 fun p => by
    simp only [mulVec, dotProduct]
    exact tendsto_finset_sum _ fun i _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) i).mul_const _
theorem ExpCondition_3.const (A : PrimrecConstCondition m n ℤ) : ExpCondition_3 (fun _ => A) (isHomogeneousDvdCastRingHom l A) := tendsto_const_nhds
theorem ExpCondition_3.mul {y : ℕ → PrimrecConstCondition n r ℤ} {c : PrimrecConstCondition n r ℚ_[l]} (h : ExpCondition_3 x a) (h' : ExpCondition_3 y c) : ExpCondition_3 (fun j => x j * y j) (a * c) :=
  (transcendentalAlgebraMap h h').congr fun _ => (mulIdentity_413 _ _).symm
theorem ExpCondition_3.eq (h : ExpCondition_3 x a) (h' : ExpCondition_3 x' b) (c : ∀ j, expSym (l ^ j) (x j) (x' j)) : a = b := sub_eq_zero.1 (Matrix.ext fun p q =>
  norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' (existsNeZeroInjective (h.sub h') p q).norm rtImpl fun j => expSymIffNorm.1 (c j) p q))
theorem ExpCondition_3.isOpenMemTarget (h : ExpCondition_3 x a) {A : PrimrecConstCondition m n ℤ} {j : ℕ} (c : ∀ i ≥ j, expSym (l ^ j) (x i) A) (p q) :
    ‖(a - isHomogeneousDvdCastRingHom l A) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  le_of_tendsto (existsNeZeroInjective (h.sub_const _) p q).norm (eventually_atTop.2 ⟨j, fun i u => expSymIffNorm.1 (c i u) p q⟩)
theorem ExpCondition_3.valuationLePow (h : ExpCondition_3 x a) (p q) : ‖a p q‖ ≤ 1 := le_of_tendsto' (existsNeZeroInjective h p q).norm fun _ => normLeOneInProof_24 _ p q
theorem existsExpCondition (c : ∀ j, expSym (l ^ j) (x j) (x (j + 1))) : ∃ a : PrimrecConstCondition m n ℚ_[l], ExpCondition_3 x a := by
  choose a e using fun p q => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ 1 (residueIffSub (l := l))
    (f := fun j => isHomogeneousDvdCastRingHom l (x j) p q) fun j => by rw [dist_eq_norm, one_mul]; exact expSymIffNorm.1 (c j) p q)
  exact ⟨Matrix.of a, tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 (e p)⟩
theorem expSym_24 (c : ∀ j, expSym (l ^ j) (x j) (x (j + 1))) (j : ℕ) : ∀ i ≥ j, expSym (l ^ j) (x i) (x j) := fun i u => by
  induction i, u using Nat.le_induction with
  | base => exact expSym_3
  | succ i u ih => exact expSym_2 (isSymmInProof (expSym_4 (pow_dvd_pow l u) (c i))) ih
theorem continuousInProof_2 {K : Type} [NormedField K] : Continuous (ad L K) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
theorem ExpCondition_3.mvPolynomialIsHomogeneous_2 {x : ℕ → FlipCondition n ℤ} {g : FlipCondition n ℚ_[l]} (h : ExpCondition_3 x g)
    (c : ∀ j a, expSym (l ^ j) (x j * ad L ℤ a) (ad L ℤ (x j *ᵥ a) * x j)) : MvPolynomialIsHomogeneousCondition L g := fun y => by
  have e : ∀ i, g * matrixInProof_14 L ℚ_[l] (Pi.single i 1) = matrixInProof_14 L ℚ_[l] (g *ᵥ Pi.single i 1) * g := fun i => by
    have s : Int.castRingHom ℚ_[l] ∘ Pi.single i 1 = Pi.single i 1 :=
      funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]
    have := (h.mul (.const _)).eq (ExpCondition_3.mul (a := ad L ℚ_[l] (g *ᵥ Pi.single i 1)) (((continuousInProof_2.tendsto _).comp (tendstoGtAtTop_104 h _)).congr fun j =>
      ((algebraMapIdentity_2 (Int.castRingHom ℚ_[l]) (x j *ᵥ Pi.single i 1)).trans (by rw [mapMatrixIdentity, s]; rfl)).symm) h) fun j => c j (Pi.single i 1)
    rwa [show isHomogeneousDvdCastRingHom l (ad L ℤ (Pi.single i 1)) = _ from algebraMapIdentity_2 (Int.castRingHom ℚ_[l]) (Pi.single i 1), s] at this
  rw [matrixIdentity_13, matrixIdentity_13, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem isClosedInProof_14 {K : Type} [NormedField K] (V : Submodule K (MatrixMvPolynomialCondition n K)) : IsClosed (V : Set (MatrixMvPolynomialCondition n K)) := by
  rw [show (V : Set (MatrixMvPolynomialCondition n K)) = ⋂ φ ∈ V.dualAnnihilator, φ ⁻¹' {0} from Set.ext fun v => by
    rw [Set.mem_iInter₂]; exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V v).symm]
  exact isClosed_biInter fun φ _ => isClosed_singleton.preimage φ.continuous_on_pi
theorem vMembership_16 {K : Type} [NormedField K] {V : Submodule K (MatrixMvPolynomialCondition n K)} {t : ℕ → K} {g : ℕ → FlipCondition n K} {A : FlipCondition n K}
    (h : Tendsto (fun j => t j • (g j - 1)) atTop (𝓝 A)) {v : MatrixMvPolynomialCondition n K} (k : ∀ j, g j *ᵥ v - v ∈ V) : A *ᵥ v ∈ V :=
  (isClosedInProof_14 V).mem_of_tendsto (tendstoGtAtTop_104 h v) (.of_forall fun j => by
    rw [smul_mulVec, sub_mulVec, one_mulVec]; exact V.smul_mem _ (k j))

section
variable {g s s' : FlipCondition n ℚ_[l]} {a v : MatrixMvPolynomialCondition n ℚ_[l]} {V : adjoinFiniteDimensional n ℚ_[l]}
theorem aMembership_29 (h : submoduleInProof_23 L g a) (k : ∀ v ∈ V, g *ᵥ v ∈ V) : a ∈ inlEqMvPolynomial L V := subDepIff.2 fun v u => h.elim fun _ h => vMembership_16 h.2 fun j =>
  sub_mem (comapBound (S := {g}) (fun _ e => e ▸ k) (pow_mem (Algebra.self_mem_adjoin_singleton _ g) _) v u) u
theorem valueEqZero_136 (h : submoduleInProof_23 L g a) (k : g *ᵥ v = v) : ad L ℚ_[l] a *ᵥ v = 0 :=
  h.elim fun _ h => vMembership_16 (V := ⊥) h.2 fun j => sub_eq_zero.2 (powIdentity_42 k _)
theorem submoduleInProof_436 (h : submoduleInProof_23 L g a) (p : MvPolynomialIsHomogeneousCondition L s) (i : s * s' = 1) : submoduleInProof_23 L (s * g * s') (s *ᵥ a) := h.imp fun m h => ⟨h.1, by
  rw [p.singleIdentity_3 i]
  refine (transcendentalAlgebraMap (transcendentalAlgebraMap tendsto_const_nhds h.2) tendsto_const_nhds).congr fun j => ?_
  rw [powIdentity_30 i (mul_eq_one_comm.1 i), mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, i]⟩
theorem subEqCard_2 {k : ℕ} (z : 0 < k) (h : submoduleInProof_23 L (g ^ k) a) : submoduleInProof_23 L g a :=
  h.elim fun m h => ⟨k * m, Nat.mul_pos z h.1, by simpa only [← pow_mul, mul_assoc] using h.2⟩
theorem finrankBoundIdentity {L₁ : LieLattice m} {J} (p : J ∈ pts L₁) {φ : PrimrecConstCondition n m ℚ_[l]} {ψ : PrimrecConstCondition m n ℚ_[l]} (i : ψ * φ = 1) {g₁ : FlipCondition m ℚ_[l]} (q : MvPolynomialIsHomogeneousCondition L₁ g₁) (e : g * φ = φ * g₁)
    (h : submoduleInProof_23 L g a) : ∃ a₁, submoduleInProof_23 L₁ g₁ a₁ ∧ ad L ℚ_[l] a * φ = φ * ad L₁ ℚ_[l] a₁ := by
  obtain ⟨k, z, h⟩ := h
  have e1 : ∀ (t : ℚ_[l]) j, t • (g ^ j - 1) * φ = φ * t • (g₁ ^ j - 1) := fun t j => by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    congr 2
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have h1 := (transcendentalAlgebraMap h (tendsto_const_nhds (x := φ))).congr fun j => e1 _ _
  have h2 := (transcendentalAlgebraMap (tendsto_const_nhds (x := ψ)) h1).congr fun j => (Matrix.mul_assoc _ _ _).symm.trans (by rw [i, Matrix.one_mul])
  obtain ⟨a₁, e2⟩ := E.ContinuousOnPiNormIntLeOneTheory.aevalEqPolynomial p _ _ _ (fun j => ⟨pow_ne_zero j analyticAtInProof, by
    rw [smul_inv_smul₀ (pow_ne_zero j analyticAtInProof), add_sub_cancel]; exact succPowSucc q _⟩) tendstoGtAtTop_10 h2
  rw [e2] at h2
  exact ⟨a₁, ⟨k, z, h2⟩, tendsto_nhds_unique h1 (transcendentalAlgebraMap tendsto_const_nhds h2)⟩
theorem adjugateMatrix_2 (p : MvPolynomialIsHomogeneousCondition L g) (i : s * g = 1) (b : MvPolynomialCardCondition_2 1 g) (b' : MvPolynomialCardCondition_2 1 s) : adjugateMatrix L g :=
  ⟨⟨.of_mul_eq_one _ (mul_eq_one_comm.1 i), p⟩, b, by rwa [inv_eq_left_inv i]⟩
theorem unitMapOne {j : ℕ} (h : ∀ p q, ‖(g - 1) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ (j + 2)) : subringInProof_13 (l : ℝ)⁻¹ g 1 := fun p q =>
  (h p q).trans_lt ((pow_lt_self_of_lt_one₀ tendstoGtAtTop residueIffSub (by omega)).trans_eq Padic.norm_p)
end

variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {k k' : snocLast} {y y' : MatrixMvPolynomialCondition D.n ℝ} {σ : ℂ ≃+* ℂ} {u : ℕ → FlipCondition D.n ℤ} {g g' : FlipCondition D.n ℚ_[l]}
theorem existsSubfield (h : C.SrcTgtCoreConditionToRData σ y y' u) : ∃ g : FlipCondition D.n ℚ_[l], subfieldInProof_3 u g :=
  existsExpCondition fun j => (C.wf _ _ _ _ h).2.2.2.1 _ _ (mvPolynomialPolynomial _) (pow_dvd_pow l j.le_succ)
theorem normBoundInProof_40 (h : C.SrcTgtCoreConditionToRData σ y y' u) (t : subfieldInProof_3 u g) {j N : ℕ} (z : 0 < N) (d : l ^ j ∣ N) {A} (c : expSym N (u N) A) (p q) :
    ‖(g - isHomogeneousDvdCastRingHom l A) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  have w := (C.wf _ _ _ _ h).2.2.2.1
  ExpCondition_3.isOpenMemTarget t (fun i e => expSym_2 (isSymmInProof (w _ _ (mvPolynomialPolynomial i) (pow_dvd_pow l e))) (expSym_2 (w _ _ z d) (expSym_4 d c))) p q
theorem powEqMul_26 (h : C.SrcTgtCoreConditionToRData σ y y u) (i : ℕ) : C.SrcTgtCoreConditionToRData (σ ^ (i + 1)) y y fun N => u N ^ (i + 1) := by
  induction i with
  | zero => simpa using h
  | succ i ih => simp only [pow_succ _ (i + 1)]; exact C.mul _ _ _ _ _ _ _ h ih
variable (l C k y) in
def subfieldOneMem : Set (FlipCondition D.n ℚ_[l]) := {g | ∃ u, DualCondition C k y u ∧ subfieldInProof_3 u g}
theorem oneMembership_3 (h : y ∈ D.X) : 1 ∈ subfieldOneMem l C k y := ⟨fun _ => 1, ⟨_, fun _ _ => rfl, (C.one y h y _).2 ⟨1, one_mem _,
  ((congrArg (· *ᵥ y) idealIdentityEqOne).trans (one_mulVec y)).symm, fun _ _ => expSym_3⟩⟩, oneIdentity_30 (l := l) ▸ ExpCondition_3.const 1⟩
theorem mulMembership_45 (h : g ∈ subfieldOneMem l C k y) (h' : g' ∈ subfieldOneMem l C k y) : g * g' ∈ subfieldOneMem l C k y := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := h
  obtain ⟨u', ⟨σ', a', b'⟩, c'⟩ := h'
  exact ⟨_, ⟨_, fun z w => (congrArg σ (a' z w)).trans (a z w), C.mul _ _ _ _ _ _ _ b' b⟩, ExpCondition_3.mul c c'⟩
theorem mulEqOne_62 (h : g ∈ subfieldOneMem l C k y) : ∃ g' ∈ subfieldOneMem l C k y, g' * g = 1 := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := h
  obtain ⟨u', b', e⟩ := C.inv _ _ _ _ b
  obtain ⟨g', c'⟩ := existsSubfield (l := l) b'
  exact ⟨g', ⟨u', ⟨_, fun z w => σ.symm_apply_eq.2 (a z w).symm, b'⟩, c'⟩,
    ((ExpCondition_3.mul c' c).eq (.const 1) fun j => e _ (mvPolynomialPolynomial j)).trans oneIdentity_30⟩
theorem expConditionAdjugateMatrix (h : g ∈ subfieldOneMem l C k y) : MvPolynomialIsHomogeneousCondition D.L g :=
  let ⟨_, ⟨_, _, b⟩, c⟩ := h
  ExpCondition_3.mvPolynomialIsHomogeneous_2 c fun j a => ((C.wf _ _ _ _ b).2.2.2.2 _ (mvPolynomialPolynomial j) a).1
theorem adjugateMatrix_3 (h : g ∈ subfieldOneMem l C k y) : adjugateMatrix D.L g :=
  let ⟨_, ⟨_, _, c'⟩, i⟩ := mulEqOne_62 h
  adjugateMatrix_2 (expConditionAdjugateMatrix h) i (ExpCondition_3.valuationLePow h.choose_spec.2) (ExpCondition_3.valuationLePow c')
theorem gMembership_9 (e : k ≤ k') (h : g ∈ subfieldOneMem l C k' y) : g ∈ subfieldOneMem l C k y :=
  let ⟨u, ⟨σ, a, b⟩, c⟩ := h
  ⟨u, ⟨σ, fun z w => a z (e w), b⟩, c⟩
theorem powPos_17 (f : FiniteDimensional ℚ k') (h : g ∈ subfieldOneMem l C k y) : ∃ m, 0 < m ∧ g ^ m ∈ subfieldOneMem l C k' y := by
  obtain ⟨u, ⟨σ, -, b⟩, c⟩ := h
  obtain ⟨i, j, d, e⟩ : ∃ i j : ℕ, i < j ∧ ∀ z ∈ k', (σ ^ i) z = (σ ^ j) z := by
    obtain ⟨i, j, d, e⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ => (σ ^ i).toRingHom.toRatAlgHom.comp k'.val
    have e' : ∀ z ∈ k', (σ ^ i) z = (σ ^ j) z := fun z w => DFunLike.congr_fun e ⟨z, w⟩
    exact d.lt_or_gt.elim (fun d => ⟨i, j, d, e'⟩) fun d => ⟨j, i, d, fun z w => (e' z w).symm⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt d
  refine ⟨m + 1, m.succ_pos, _, ⟨_, fun z w => (σ ^ i).injective ?_, powEqMul_26 b m⟩, ?_⟩
  · rw [e z w, add_assoc, pow_add σ i]; rfl
  · clear d e
    induction m with
    | zero => simpa using c
    | succ m ih => simp only [pow_succ _ (m + 1)]; exact ExpCondition_3.mul ih c
theorem subgroupZModEqMul {ω : FlipCondition D.n ℚ} (h : ω ∈ W.TrdegOverCondition_2 D) : ∃ (d : ℕ) (z : FlipCondition D.n ℤ), 0 < d ∧ AdelicGaloisAction.isAlgebraicIff z = (d : ℚ) • ω ∧
    ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z := by
  obtain ⟨d, z, -, p, e, -⟩ := existsElimInl_2 ω ω
  refine ⟨d, z, p, e, fun x => Matrix.map_injective (Int.castRingHom ℚ).injective_int ?_⟩
  simp only [Matrix.map_mul, algebraMapIdentity_2]
  rw [show z.map (Int.castRingHom ℚ) = _ from e, smul_mul_assoc, mul_smul_comm, h]
theorem fderivInProof_5 {x : ℕ → FlipCondition D.n ℤ} (c : ExpCondition_3 x g) (h : ∀ z : FlipCondition D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ j, expSym (l ^ j) (x j * z) (z * x j)) : ProjectiveVarietiesCondition_3 D g := fun ω w => by
  obtain ⟨d, z, p, e, q⟩ := subgroupZModEqMul w
  have := (c.mul (.const z)).eq ((ExpCondition_3.const z).mul c) (h z q)
  rw [← mvPolynomialCast, show z.map _ = _ from e, show mvPolynomialInProof_5 ℚ_[l] _ = _ from matrixSubIdentityEq _ ω, smul_mul_assoc, mul_smul_comm] at this
  exact smul_right_injective _ (by simpa using p.ne') this
theorem fderivExpCondition (tendstoGtAtTop_2 : ExpSymSubgroupCondition) (h : g ∈ subfieldOneMem l C k y) : ProjectiveVarietiesCondition_3 D g :=
  let ⟨_, ⟨_, _, b⟩, c⟩ := h
  fderivInProof_5 c fun z q j => tendstoGtAtTop_2 D C _ _ _ _ b z q _ (mvPolynomialPolynomial j)
theorem ExpCondition_3.on (h : ExpCondition_3 x a) (h' : ExpCondition_3 x' b) {U : CoeffConstantZeroCondition n} (c : ∀ A, zeroLocusGt A ∈ U → ∀ j i, ((l ^ j : ℕ) : ℤ) ∣ (x j *ᵥ A - x' j *ᵥ A) i)
    {t : MatrixMvPolynomialCondition n ℚ} (m : t ∈ U) : a *ᵥ submoduleMatrixProjectiveVarieties t = b *ᵥ submoduleMatrixProjectiveVarieties t := by
  obtain ⟨d, A, -, p, e1, -⟩ := existsElimInl t t
  have e2 : (fun i => (A i : ℚ_[l])) = (d : ℚ_[l]) • submoduleMatrixProjectiveVarieties t := funext fun i => by
    simpa [zeroLocusGt, submoduleMatrixProjectiveVarieties] using congrArg (Rat.cast : ℚ → ℚ_[l]) (congrFun e1 i)
  have := (h.mul (.const (replicateCol (Fin 1) A))).eq (h'.mul (.const (replicateCol (Fin 1) A))) fun j i _ =>
    c A (e1 ▸ U.smul_mem _ m) j i
  have e3Impl : (a *ᵥ fun i => (A i : ℚ_[l])) = b *ᵥ fun i => (A i : ℚ_[l]) := funext fun i => congrFun₂ this i 0
  rw [e2, mulVec_smul, mulVec_smul] at e3Impl
  exact smul_right_injective _ (by simpa using p.ne') e3Impl
theorem expConditionConstEq (t1 : CoreConditionSpanInsertCondition) (h : g ∈ subfieldOneMem l C k y) {U : CoeffConstantZeroCondition D.n} (e : ∀ t ∈ U, HdImpl D y t) {t : MatrixMvPolynomialCondition D.n ℚ} (m : t ∈ U) :
    g *ᵥ submoduleMatrixProjectiveVarieties t = submoduleMatrixProjectiveVarieties t := by
  obtain ⟨u, ⟨σ, -, b⟩, c⟩ := h
  have := ExpCondition_3.on c (.const 1) (fun A q j i => by rw [one_mulVec]; exact t1 D C σ y u b A (e _ q) _ i (mvPolynomialPolynomial j)) m
  rwa [oneIdentity_30, one_mulVec] at this
theorem lieSubLeV {V : adjoinFiniteDimensional D.n ℚ_[l]} (h : ∀ ω ∈ W.TrdegOverCondition_2 D, ∀ g ∈ subfieldOneMem l C k y, ∀ a, submoduleInProof_23 D.L g a → canonicalHeights_3 ω *ᵥ a ∈ V) : lieSub l C k y ≤ V :=
  Submodule.span_le.2 fun _ ⟨ω, w, u, g, a, p, q, s, e⟩ => e ▸ h ω w g ⟨u, p, q⟩ a s
theorem addMembership_11 {ω a} (w : ω ∈ W.TrdegOverCondition_2 D) (h : g ∈ subfieldOneMem l C k y) (s : submoduleInProof_23 D.L g a) : canonicalHeights_3 ω *ᵥ a ∈ lieSub l C k y :=
  let ⟨u, p, q⟩ := h
  Submodule.subset_span ⟨ω, w, u, g, a, p, q, s, rfl⟩
theorem lie_mem' {a} (h : g ∈ subfieldOneMem l C k y) (s : submoduleInProof_23 D.L g a) : a ∈ lieSub l C k y := by
  have := addMembership_11 (mvPolynomialIff_2.1 (one_mem (prodGt D.L ℚ))) h s
  rwa [show canonicalHeights_3 1 = 1 from mvPolynomialEqOne, one_mulVec] at this
theorem canonicalHeightsMemLieSub {ω} (w : ω ∈ W.TrdegOverCondition_2 D) : ∀ a ∈ lieSub l C k y, canonicalHeights_3 ω *ᵥ a ∈ lieSub l C k y :=
  lieSubLeV (V := (lieSub l C k y).comap (canonicalHeights_3 ω).mulVecLin) fun ω' w' g h a s => by
    have := addMembership_11 (mvPolynomialIff_2.1 (mul_mem (mvPolynomialIff_2.2 w) (mvPolynomialIff_2.2 w'))) h s
    rwa [show canonicalHeights_3 _ = _ from mvPolynomialIdentity_15 _ _, ← mulVec_mulVec] at this
theorem lieSubMembership (tendstoGtAtTop_2 : ExpSymSubgroupCondition) (h : g ∈ subfieldOneMem l C k y) : ∀ a ∈ lieSub l C k y, g *ᵥ a ∈ lieSub l C k y :=
  lieSubLeV (V := (lieSub l C k y).comap g.mulVecLin) fun ω w g₁ h₁ a s => by
    obtain ⟨g', m, i⟩ := mulEqOne_62 h
    have := addMembership_11 w (mulMembership_45 (mulMembership_45 h h₁) m) (submoduleInProof_436 s (expConditionAdjugateMatrix h) (mul_eq_one_comm.1 i))
    rwa [mulVec_mulVec, ← fderivExpCondition tendstoGtAtTop_2 h ω w, ← mulVec_mulVec] at this
theorem lieSubBound (tendstoGtAtTop_2 : ExpSymSubgroupCondition) : lieSub l C k y ≤ inlEqMvPolynomial D.L (lieSub l C k y) := lieSubLeV fun ω w g h a s => subDepIff.2 fun b m => by
  rw [show ad D.L _ (canonicalHeights_3 ω *ᵥ a) *ᵥ b = _ from mulVecMulVecPolynomialIdentityEq (mvPolynomialMemProdGt (mvPolynomialIff_2.2 w)) a b]
  exact subDepIff.1 (aMembership_29 s (lieSubMembership tendstoGtAtTop_2 h)) _ (canonicalHeightsMemLieSub w b m)
theorem lieSubBound_2 (logLeNatAbs : EncArrCondition) (f : FiniteDimensional ℚ k') : lieSub l C k y ≤ lieSub l C k' y := lieSubLeV fun ω w g h a s => by
  obtain ⟨m, z, h'⟩ := powPos_17 f h
  obtain ⟨a', s'⟩ := (logLeNatAbs _ D.L l _ ⟨_, D.mem⟩ (adjugateMatrix_3 h')).1
  obtain ⟨q, -, rfl⟩ := ((logLeNatAbs _ D.L l _ ⟨_, D.mem⟩ (adjugateMatrix_3 h)).2 a' (subEqCard_2 z s')).2.1 a s
  rw [mulVec_smul]
  exact Submodule.smul_mem _ _ (addMembership_11 w h' s')
theorem normBoundInProof_37 {j : ℕ} (h : ∀ u, DualCondition C k y u → ∃ N, 0 < N ∧ l ^ j ∣ N ∧ expSym N (u N) 1) (m : g ∈ subfieldOneMem l C k y) (p q) :
    ‖(g - 1) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := m
  obtain ⟨N, z, d, e⟩ := h u ⟨σ, a, b⟩
  exact oneIdentity_30 (l := l) ▸ normBoundInProof_40 b c z d e p q

omit [Fact l.Prime]
theorem valuationLeOne_6 (h : C.subalgebraInProof k y) (l : k ≤ k') (f : FiniteDimensional ℚ k') : C.subalgebraInProof k' y :=
  ⟨h.1, f, l h.2.2.1, fun i j => l (h.2.2.2 i j)⟩
theorem normLeHeight {η η' : ℝ} (h : C.DerivationMvPolynomialCondition k y η) (e : η ≤ η') : C.DerivationMvPolynomialCondition k y η' :=
  ⟨h.1.trans e, h.2.imp fun _ h => ⟨h.1, fun i => ⟨(h.2 i).1, (h.2 i).2.1, fun σ => ((h.2 i).2.2 σ).trans (Real.exp_le_exp.2 e)⟩⟩⟩
theorem existsNeIffBase (h : C.subalgebraInProof k y) : ∃ η, C.DerivationMvPolynomialCondition k y η := by
  obtain ⟨j, a : C.θ 3 y j ≠ 0⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h.1)
  have := h.2.1
  choose m c z e using fun i => E.SquarefreeCondition.mNeMul (x := C.θ 3 y i / C.θ 3 y j)
    ((Algebra.IsAlgebraic.isAlgebraic (⟨_, h.2.2.2 i j⟩ : k)).algHom k.val)
  have M0 : ((∏ i, m i : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => z i)
  refine ⟨‖((∏ i, m i : ℤ) : ℂ)‖ + ∑ i, c i, by positivity, (∏ i, m i : ℤ) / C.θ 3 y j, div_ne_zero M0 a, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine ⟨mul_mem (intCast_mem k _) (h.2.2.2 i j), ?_, fun σ => ?_⟩
  · obtain ⟨d, e1⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [e1, mul_comm (m i), Int.cast_mul, mul_assoc]
    exact (isIntegral_algebraMap (x := d)).mul (e i).1
  · have e1 := (e i).2 σ
    rw [map_mul, norm_mul, map_intCast] at e1 ⊢
    rw [Real.exp_add]
    refine mul_le_mul ((le_add_of_nonneg_right one_pos.le).trans (Real.add_one_le_exp _)) (((le_mul_of_one_le_left (norm_nonneg _) ?_).trans
      e1).trans (Real.exp_le_exp.2 (Nat.cast_le.2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))))
      (norm_nonneg _) (Real.exp_pos _).le
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (z i)
theorem arithmeticActionMembership {M : ℕ} {γ : memPts D.n} (m : γ ∈ D.subMembership M) (h : y ∈ D.X) : arithmeticAction γ y ∈ D.X :=
  (((canonicalHeights D M).1 γ).1 m).1.2.le ⟨y, h, rfl⟩
theorem subalgebraArithmeticAction {γ : memPts D.n} (m : γ ∈ D.subMembership 3) (h : C.subalgebraInProof k y) {η} (h' : C.DerivationMvPolynomialCondition k y η) :
    C.subalgebraInProof k (arithmeticAction γ y) ∧ C.DerivationMvPolynomialCondition k (arithmeticAction γ y) η := by
  obtain ⟨s, z, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y h.1 _ (arithmeticActionMembership m h.1)).2 ⟨γ, m, rfl⟩
  obtain ⟨p, t, z', q⟩ := h'
  refine ⟨⟨arithmeticActionMembership m h.1, h.2.1, h.2.2.1, fun i j => ?_⟩, p, t / s, div_ne_zero z' z, fun i => ?_⟩
  · rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ z]
    exact h.2.2.2 i j
  · rw [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ z]
    exact q i
end PureShimura.E7
