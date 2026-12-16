import P.PureShimuraVarieties.LieLattices.IsIntegralIntCastSmulDotProduct
import P.PureShimuraVarieties.LieLattices.ContainsSpecialLinear

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.IdealMvPolynomialCondition_12
open Matrix Module Complex PureShimura.L PureShimura.Top.U PureShimura.H.MaxStepsIsLeTheory PureShimura.AdelicGaloisAction.ExistsEvalEqIffExistsEqMulSelfTheory PureShimura.Top.TopAdjoinIUnionTheory
open SpecialPointFrobenius (valuationSubringArithmeticAction rtImpl)
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction)
open H (evalGtIdentity)
open matrixInProof_3 (DenEqvCondition)
variable {n : ℕ} {D : Dt} {x y : MatrixMvPolynomialCondition D.n ℝ} {α β : FlipCondition D.n ℚ} {d d' : ℕ}

theorem subsemiringDepEqCast_2 (c : D.FiniteDimensionalStarCondition y) (K : Top.dualNumber) [FiniteDimensional ℚ K] [IsGalois ℚ K] (matrixInProof_172 : I ∈ K) (grpOverEqSpan : ∀ i, comapIdentity y i ∈ K) :
    ∃ s : (K ≃ₐ[ℚ] K) → valuationSubringArithmeticAction, (∀ τ (a : K), s τ a = τ a) ∧ ∀ a ∈ K, a ≠ 0 → ∃ g, D.subsemiringDep D g ∧ matrixInProof_4 g *ᵥ y = y ∧
      g.map Rat.cast = ((Finset.univ.toList.map s).map fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a).map σ).prod := by
  classical
  let ι : FlipCondition D.n K →+* FlipCondition D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have smImpl : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have tendstoGtAtTop : D.ofRealIdentity_2 y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, grpOverEqSpan i⟩, algebraMapIdentity_2 _ _⟩
  have k2Impl : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.natDegreeNeEval_2 y ∈ ι.range := neg_mem (smImpl _ k2Impl _ (add_mem (smImpl _ matrixInProof_172 _ tendstoGtAtTop) (pow_mem tendstoGtAtTop 2)))
  have r2 : D.pm y ∈ ι.range := smImpl _ k2Impl _ (sub_mem (smImpl _ matrixInProof_172 _ tendstoGtAtTop) (pow_mem tendstoGtAtTop 2))
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (SiegelModularVarieties.F.cardinalInProof K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  replace hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := hs
  have cm : ∀ (σ : ℂ ≃+* ℂ) a b, Commute ((evalGtIdentity D y a).map σ) (evalGtIdentity D y b) := fun σ a b => by
    have k : Commute (σ.symm.mapMatrix (D.ofRealIdentity_2 y)) (D.ofRealIdentity_2 y) := by
      have := mulIdentity_3 (L := D.L) (comapIdentity y) (σ.symm ∘ comapIdentity y)
      rw [show ad D.L ℂ (comapIdentity y) *ᵥ _ = 0 from comapIdentityEqZero c _, valueEqZero] at this
      exact (congrArg (Commute · _) (algebraMapIdentity_2 σ.symm.toRingHom (comapIdentity y))).mpr (sub_eq_zero.1 this.symm).symm
    exact commuteInProof_21 b ((congrArg (Commute _) (σ.mapMatrix.apply_symm_apply _)).mp ((commuteInProof_21 a k).map σ.mapMatrix).symm)
  refine ⟨s, hs, fun a isNonarchimedeanFactorial a0 => ?_⟩
  have l1 := Finset.nodup_toList (Finset.univ : Finset (K ≃ₐ[ℚ] K))
  have l2Impl := fun τ : K ≃ₐ[ℚ] K => Finset.mem_toList.2 (Finset.mem_univ τ)
  generalize (Finset.univ : Finset (K ≃ₐ[ℚ] K)).toList = l at l1 l2Impl ⊢
  obtain ⟨m, hm⟩ : evalGtIdentity D y a ∈ ι.range := add_mem (add_mem (smImpl _ isNonarchimedeanFactorial _ r1) (smImpl _ (inv_mem isNonarchimedeanFactorial) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (evalGtIdentity D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ => by
    have := Commute.map (Commute.of_map inj (x := m.map (τ⁻¹ * ρ)) (y := m) (by
      rw [← e, hm]; exact cm _ a a)) (τ : K →+* K).mapMatrix
    rwa [mp, mul_inv_cancel_left] at this
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (l2Impl τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, l2Impl _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  have eg : (of g).map (Rat.cast : ℚ → ℂ) = ((l.map s).map fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a).map σ).prod := by
    rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
      ← List.map_map, ← map_list_prod]
    exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ : MvPolynomialIsHomogeneousCondition D.L ((of g).map (Rat.cast : ℚ → ℂ)) ∧ IsUnit ((of g).map (Rat.cast : ℚ → ℂ)) ∧
      (of g).map (Rat.cast : ℚ → ℂ) *ᵥ comapIdentity y = comapIdentity y := by
    rw [eg]
    refine List.prod_induction (fun M => MvPolynomialIsHomogeneousCondition D.L M ∧ IsUnit M ∧ M *ᵥ comapIdentity y = comapIdentity y) (fun M M' p q => ⟨p.1.mul q.1,
      p.2.1.mul q.2.1, by rw [← mulVec_mulVec, q.2.2, p.2.2]⟩) ⟨fun x => by rw [one_mul, mul_one, one_mulVec], isUnit_one,
        one_mulVec _⟩ fun M k => ?_
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 k
    obtain ⟨h1, h2⟩ := powIdentityCharZero c.1 a0
    have z : evalGtIdentity D y a *ᵥ (σ.symm ∘ comapIdentity y) = σ.symm ∘ comapIdentity y := by
      rw [addMulVecSubMulVecEq a (s := 0) (by rw [homogeneousComponentEqBind, smul_mulVec, show ad D.L ℂ (comapIdentity y) *ᵥ _ = 0 from comapIdentityEqZero c _, smul_zero, zero_smul])]
      simp [subMemSubmodule]
    refine ⟨mapMatrixInProof σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr h1),
      (IsUnit.of_mul_eq_one _ h2).map σ.mapMatrix, funext fun i => ?_⟩
    have := σ.toRingHom.map_mulVec (evalGtIdentity D y a) (σ.symm ∘ comapIdentity y) i
    rw [z, show σ.toRingHom ∘ σ.symm ∘ comapIdentity y = comapIdentity y from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans (σ.apply_symm_apply _)
  have fx : matrixInProof_4 (of g) *ᵥ y = y := funext fun i => ofReal_injective (congrFun ((comapIdentityEqOfReal _ y).trans ((congrArg (· *ᵥ comapIdentity y)
    (Matrix.ext fun i j => ofReal_ratCast _)).trans continuousLinearMapInProof)) i)
  exact ⟨of g, idealIsGeneral c.1 g1 g2 fx, fx, eg⟩

theorem isIntegralIffPolynomial {A : FlipCondition n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B : FlipCondition n ℤ, B.map (Int.castRingHom ℚ) = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast _)⟩
theorem integrableGtMeasure {A B : FlipCondition n ℚ} (h : ∀ i j, (d * A i j).den = 1) (h' : ∀ i j, (d' * B i j).den = 1) :
    ∀ i j, ((d * d' : ℕ) * (A * B) i j).den = 1 :=
  let ⟨a, e⟩ := isIntegralIffPolynomial.1 h; let ⟨b, e'⟩ := isIntegralIffPolynomial.1 h'
  isIntegralIffPolynomial.2 ⟨a * b, by rw [Matrix.map_mul, e, e', smul_mul_smul_comm, Nat.cast_mul]⟩
theorem mulEqAntidiagonal (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) := ⟨SubalgebraMatrixCondition_2.mul h'.1 h.1, fun y a => by
  change matrixInProof_4 (α * β) *ᵥ y ∈ _
  rw [mulIdentity_4, ← mulVec_mulVec]
  exact h.2 _ (h'.2 y a)⟩
theorem mulApplyOfRealAdd (h : DenEqvCondition D D d α) (h' : DenEqvCondition D D d' β) : DenEqvCondition D D (d * d') (α * β) :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; let ⟨a', b', γ', e', f', g', i'⟩ := h'
  ⟨mul_pos a a', mulEqAntidiagonal b b', γ' * γ, mulEqAntidiagonal e' e, by rw [mul_assoc, ← mul_assoc γ, f, one_mul, f'],
    by rw [mul_assoc, ← mul_assoc β, g', one_mul, g], fun k l => ⟨integrableGtMeasure (fun k l => (i k l).1) (fun k l => (i' k l).1) k l,
      mul_comm d' d ▸ integrableGtMeasure (fun k l => (i' l k).2) (fun k l => (i l k).2) l k⟩⟩
theorem addIff (h : DenEqvCondition D D d α) : ∃ β, DenEqvCondition D D d β ∧ β * α = 1 :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; ⟨γ, ⟨a, e, α, b, g, f, fun k l => (i l k).symm⟩, f⟩
theorem subMembershipOnePos (lv : F.CanonicalHeightsImpl) {γ} (h : γ ∈ D.subMembership 3) : DenEqvCondition D D 1 (algebraMapIffMul γ) :=
  have k := fun γ (h : γ ∈ D.subMembership 3) => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  ⟨one_pos, k γ h, algebraMapIffMul γ⁻¹, k _ (inv_mem h), (idealIdentityIdentity γ).2, (idealIdentityIdentity γ).1, fun i j => by simp [algebraMapIffMul]⟩
theorem mvPolynomialIdentity_219 (h : D.Hom D α) (e : matrixInProof_4 α *ᵥ x = x) (σ : valuationSubringArithmeticAction) : ad D.L ℂ (prodMemF x σ) * mvPolynomialInProof_5 ℂ α = mvPolynomialInProof_5 ℂ α * ad D.L ℂ (prodMemF x σ) := by
  rw [SubalgebraMatrixCondition_2.ofRealIdentity_3 ℂ h.1, prodMemF, ← mvPolynomialPolynomial_3, mulVec_smul, show mvPolynomialInProof_5 ℂ α *ᵥ comapIdentity x = comapIdentity x from (congrArg (· *ᵥ comapIdentity x)
    (Matrix.ext fun i j => (ofReal_ratCast _).symm)).trans ((comapIdentityEqOfReal _ x).symm.trans (congrArg comapIdentity e))]
theorem existsCoprime {p : ℕ} (v : MatrixSubmoduleArithmeticAction p) (hx : x ∈ D.X) (h : D.subsemiringDep D α) (e : matrixInProof_4 α *ᵥ x = x) (a : mvPolynomialInProof_5 ℂ α ∈ (subringInProof_3 v.sumLeMul).matrix) {M}
    (b : M ∈ (subringInProof_3 v.sumLeMul).matrix) (i : mvPolynomialInProof_5 ℂ α * M = 1) : ∃ d, d.Coprime p ∧ DenEqvCondition D D d α := by
  have u : IsUnit α.det := Ne.isUnit fun z => by
    have := congrArg det i
    rw [det_mul, mvPolynomialInProof_5, ← Rat.cast_det, z, Rat.cast_zero, zero_mul, det_one] at this
    exact zero_ne_one this
  have f := nonsing_inv_mul α u
  obtain rfl : mvPolynomialInProof_5 ℂ α⁻¹ = M := by rw [← mul_one (mvPolynomialInProof_5 ℂ α⁻¹), ← i, ← mul_assoc, ← mvPolynomialIdentity_15, f, mvPolynomialEqOne, one_mul]
  have k : ∀ (t : ℚ) (d : ℕ), t.den ∣ d → (d * t).den = 1 := by
    rintro t _ ⟨s, rfl⟩
    rw [Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  refine ⟨∏ q : _ × _, (α q.1 q.2).den * (α⁻¹ q.2 q.1).den, Nat.Coprime.prod_left fun q _ =>
    (denCoprime v (a _ _)).mul_left (denCoprime v (b _ _)), Finset.prod_pos fun q _ => mul_pos (Rat.den_pos _) (Rat.den_pos _), h.2.2, α⁻¹,
    (idealIsGeneral hx (MvPolynomialIsHomogeneousCondition.fderivIdentity (SubalgebraMatrixCondition_2.ofRealIdentity_3 ℂ h.2.2.1) i) (IsUnit.of_mul_eq_one_right _ i) (by
      rw [← congrArg (matrixInProof_4 α⁻¹ *ᵥ ·) e, mulVec_mulVec, ← mulIdentity_4, f, matrixEqOne, one_mulVec])).2.2, f, mul_nonsing_inv α u, fun i j => ?_⟩
  have := Finset.dvd_prod_of_mem (fun q : _ × _ => (α q.1 q.2).den * (α⁻¹ q.2 q.1).den) (Finset.mem_univ (i, j))
  exact ⟨k _ _ ((dvd_mul_right _ _).trans this), k _ _ ((dvd_mul_left _ _).trans this)⟩
theorem mapMatrixIdentity_16 (a : ℂ) (σ : valuationSubringArithmeticAction) : (evalGtIdentity D x a).map σ = σ a • noncommRing (ad D.L ℂ (prodMemF x σ)) + (σ a)⁻¹ • noncommRing_2 (ad D.L ℂ (prodMemF x σ)) +
    (1 - noncommRing (ad D.L ℂ (prodMemF x σ)) - noncommRing_2 (ad D.L ℂ (prodMemF x σ))) := by
  have s : ∀ (c : ℂ) (M : FlipCondition D.n ℂ), σ.toRingHom.mapMatrix (c • M) = σ c • σ.toRingHom.mapMatrix M := fun c M =>
    Matrix.ext fun i j => map_mul σ _ _
  change σ.toRingHom.mapMatrix _ = _
  simp only [toRingHomIdentity_4, evalGtIdentity, comapIdentityIdentity_2, comapIdentityIdentity_5, noncommRing, noncommRing_2, map_add, map_sub, map_mul, map_one, s, map_inv₀, map_ofNat]
theorem addMulVecSubMulVecEq_2 (a : ℂ) (σ : valuationSubringArithmeticAction) {s : ℂ} {z} (e : ad D.L ℂ (prodMemF x σ) *ᵥ z = s • z) : (evalGtIdentity D x a).map σ *ᵥ z = subMemSubmodule (σ a) s • z := by
  simp only [mapMatrixIdentity_16, noncommRing, noncommRing_2, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, e, mulVec_smul, subMemSubmodule]
  module
theorem genMembership_7 {R : Subring ℂ} {a : ℂ} {σ : valuationSubringArithmeticAction} (t : (2 : ℂ)⁻¹ ∈ R) (h : ∀ i, prodMemF x σ i ∈ R) (a1 : σ a ∈ R) (a2 : (σ a)⁻¹ ∈ R) :
    (evalGtIdentity D x a).map σ ∈ R.matrix := by
  have s : ∀ c ∈ R, ∀ M : FlipCondition D.n ℂ, M ∈ R.matrix → c • M ∈ R.matrix := fun c u M w i j => R.mul_mem u (w i j)
  have k : ad D.L ℂ (prodMemF x σ) ∈ R.matrix := sum_mem fun i _ => s _ (h i) _ fun _ _ => intCast_mem R _
  have k1Impl : noncommRing _ ∈ R.matrix := s _ t _ (sub_mem (mul_mem k k) k)
  have k2Impl : noncommRing_2 _ ∈ R.matrix := s _ t _ (add_mem k (mul_mem k k))
  exact mapMatrixIdentity_16 a σ ▸ add_mem (add_mem (s _ a1 _ k1Impl) (s _ a2 _ k2Impl)) (sub_mem (sub_mem (one_mem _) k1Impl) k2Impl)
theorem prodIdentity_196 {ι : Type} {M : ι → FlipCondition n ℂ} {f : ι → ℂ} {z} (h : ∀ i, M i *ᵥ z = f i • z) (l : List ι) :
    (l.map M).prod *ᵥ z = (l.map f).prod • z := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul,
      mul_comm]
def mapDomainEqDegree (k : ℤ) : ℤ := if k = 0 then 2 else if k = 1 then 4 else 1
theorem c3Impl {k : ℤ} (h : |k| ≤ 1) : k = 0 ∨ k = 1 ∨ k = -1 := by have := abs_le.1 h; omega
section
variable {p : ℕ} (v : MatrixSubmoduleArithmeticAction p) {a b : ℂ} {k k' : ℤ}
theorem mapIsIntegralIntMapMulLe (h : IsIntegral ℤ a) : v.ν a ≤ 1 := xMemO { subringInProof_3 v.sumLeMul with
  mem_or_inv_mem' := fun x => (le_total (v.ν x) 1).imp id fun l => (map_inv₀ v.ν x).trans_le (inv_le_one_of_one_le₀ l) } h
theorem oneIdentity_270 (h : v.ν (a - 1) < 1) : v.ν a = 1 := by simpa using detNeTrace v.sumLeMul h
theorem mulLtOne_17 (h : v.ν (a - 1) < 1) (h' : v.ν (b - 1) < 1) : v.ν (a * b - 1) < 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact addStrictBound v.sumLeMul (by rwa [map_mul, oneIdentity_270 v h, one_mul]) h
theorem mulIdentity_477 (h : v.ν (a - 1) < 1) (l : |k| ≤ 1) : v.ν (subMemSubmodule a k - 1) < 1 ∧ subMemSubmodule (2 * a) k * mapDomainEqDegree k = 2 * subMemSubmodule a k := by
  have a0 : a ≠ 0 := v.ν.pos_iff.1 (one_pos.trans_eq (oneIdentity_270 v h).symm)
  obtain rfl | rfl | rfl := c3Impl l
  · simp [subMemSubmodule, mapDomainEqDegree]
  · refine ⟨?_, by simp [subMemSubmodule, mapDomainEqDegree]; ring⟩
    rwa [show subMemSubmodule a (1 : ℤ) - 1 = -a⁻¹ * (a - 1) by simp [subMemSubmodule]; field_simp; ring, map_mul, v.ν.map_neg, map_inv₀, oneIdentity_270 v h,
      inv_one, one_mul]
  · exact ⟨by simpa [subMemSubmodule] using h, by simp [subMemSubmodule, mapDomainEqDegree]⟩
theorem kIdentity_16 (mulVecAddMulVecSmul : ¬ p ∣ 6) (l : |k| ≤ 1) (l' : |k'| ≤ 1) (h : v.ν (a * mapDomainEqDegree k / 2 - 1) < 1) (h' : v.ν (b * mapDomainEqDegree k' / 2 - 1) < 1)
    (e : v.ν (a - b) < 1) : k = k' := by_contra fun z => by
  have u : ∀ t : ℤ, t ∣ 6 ^ 2 → v.ν t = 1 := fun t w => mvPolynomialIdentity v.sumLeMul v.hp.1 (SpecialPointFrobenius.valuationLePow_4 v) fun q =>
    mulVecAddMulVecSmul (v.hp.1.dvd_of_dvd_pow (n := 2) (by exact_mod_cast q.trans w))
  have t : mapDomainEqDegree k ∣ 6 ^ 2 ∧ mapDomainEqDegree k' ∣ 6 ^ 2 ∧ mapDomainEqDegree k - mapDomainEqDegree k' ∣ 6 ^ 2 := by
    revert z
    obtain rfl | rfl | rfl := c3Impl l <;> obtain rfl | rfl | rfl := c3Impl l' <;> decide
  have primrecGtUnpair : v.ν 2 = 1 := by simpa using u 2 (by decide)
  have b1Impl := oneIdentity_270 v h'
  rw [map_div₀, map_mul, u _ t.2.1, primrecGtUnpair, mul_one, div_one] at b1Impl
  have := subStrictBound_2 v.sumLeMul (subStrictBound_2 v.sumLeMul h h') (show v.ν ((a - b) * mapDomainEqDegree k / 2) < 1 by rwa [map_div₀, map_mul, u _ t.1, primrecGtUnpair, mul_one, div_one])
  rw [show _ - _ - (a - b) * mapDomainEqDegree k / 2 = b * (mapDomainEqDegree k - mapDomainEqDegree k' : ℤ) / 2 by push_cast; ring, map_div₀, map_mul, u _ t.2.2, primrecGtUnpair, b1Impl] at this
  simp at this
end

def subringPadicAlgCl (D : Dt) {p : ℕ} (v : MatrixSubmoduleArithmeticAction p) (x : MatrixMvPolynomialCondition D.n ℝ) (δ : FlipCondition D.n ℚ) : Prop := (∃ d, d.Coprime p ∧ DenEqvCondition D D d δ) ∧ matrixInProof_3.algebraicIndependentEqZero δ x = x ∧
  ∃ wt : ℂ → ℤ, (∀ z b, matrixInProof_3.idealEqFinrank δ *ᵥ z = b • z → ad D.L ℂ (I • comapIdentity x) *ᵥ z = (wt b : ℂ) • z) ∧
    ∀ b ∈ rtImpl δ, (∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (b - q) < ε) ∧ ∀ b' ∈ rtImpl δ, v.ν (b - b') < 1 → wt b = wt b'
theorem idealMemAdjoin (c : D.FiniteDimensionalStarCondition x) {N p : ℕ} (totalDegreeIffEval : D.MatrixSubmoduleCondition (D.subDep x) N) (v : MatrixSubmoduleArithmeticAction p) (mulVecAddMulVecSmul : ¬ p ∣ 6) (filterIdentity : ¬ (p : ℤ) ∣ N * (isKillingDistinct D.L ℤ).det)
    (K : Top.dualNumber) [FiniteDimensional ℚ K] [IsGalois ℚ K] (matrixInProof_172 : I ∈ K) (cardBound_4 : ∀ i, comapIdentity x i ∈ K) (o : SpecialPointFrobenius.One v K) :
    ∃ δ, subringPadicAlgCl D v x δ := by
  classical
  obtain ⟨s, hs, t⟩ := subsemiringDepEqCast_2 c K matrixInProof_172 cardBound_4
  obtain ⟨a, a1, a2⟩ := valuationSubringInProof_3 v.sumLeMul v.hp.1.ne_zero (SpecialPointFrobenius.valuationLePow_4 v) o.2
  have primrecGtUnpair : v.ν 2 = 1 := by
    simpa using mvPolynomialIdentity v.sumLeMul v.hp.1 (SpecialPointFrobenius.valuationLePow_4 v) (t := 2) fun q => mulVecAddMulVecSmul ((Int.natCast_dvd.1 q).trans (by decide))
  replace a1 : v.ν (a / 2 - 1) < 1 := by rwa [show (a : ℂ) / 2 - 1 = (a - 2) / 2 by ring, map_div₀, primrecGtUnpair, div_one]
  have a3 : ∀ τ, v.ν (s τ a) = 1 := fun τ => by
    rw [hs]
    obtain rfl | e := eq_or_ne τ 1
    · simpa [primrecGtUnpair] using oneIdentity_270 v a1
    · exact oneIdentity_270 v (a2 τ e)
  have a0 : (a : ℂ) ≠ 0 := fun z => by simpa [z] using a3 1
  obtain ⟨g, g1, g2, continuousLinearMapInProof⟩ := t a a.2 a0
  rw [List.map_map] at continuousLinearMapInProof
  have hi : ∀ σ i, prodMemF x σ i ∈ subringInProof_3 v.sumLeMul := fun σ i => by
    have := mapIsIntegralIntMapMulLe v (isIntegralDet_3 c totalDegreeIffEval σ i)
    rwa [← Int.cast_natCast, ← Int.cast_mul, map_mul, mvPolynomialIdentity v.sumLeMul v.hp.1 (SpecialPointFrobenius.valuationLePow_4 v) filterIdentity, one_mul] at this
  have t2 : (2 : ℂ)⁻¹ ∈ subringInProof_3 v.sumLeMul := (map_inv₀ v.ν 2).trans_le (by rw [primrecGtUnpair, inv_one])
  have a4Impl : ∀ τ, (s τ a)⁻¹ ∈ subringInProof_3 v.sumLeMul := fun τ => (map_inv₀ v.ν _).trans_le (by rw [a3, inv_one])
  obtain ⟨m1, M, prodEqMul, maxLeMaxRightMap⟩ : mvPolynomialInProof_5 ℂ g ∈ (subringInProof_3 v.sumLeMul).matrix ∧ ∃ M ∈ (subringInProof_3 v.sumLeMul).matrix, mvPolynomialInProof_5 ℂ g * M = 1 := by
    rw [mvPolynomialInProof_5, continuousLinearMapInProof]
    refine List.prod_induction (fun A : FlipCondition D.n ℂ => A ∈ (subringInProof_3 v.sumLeMul).matrix ∧ ∃ M ∈ (subringInProof_3 v.sumLeMul).matrix, A * M = 1)
      (fun A B ⟨p1, M, p2, p3Impl⟩ ⟨q1Impl, M', q2Impl, q3Impl⟩ => ⟨mul_mem p1 q1Impl, M' * M, mul_mem q2Impl p2, by
        rw [mul_assoc, ← mul_assoc B, q3Impl, one_mul, p3Impl]⟩) ⟨one_mem _, 1, one_mem _, one_mul _⟩ (List.forall_mem_map.2 fun τ _ =>
      ⟨genMembership_7 t2 (hi _) (a3 τ).le (a4Impl τ), _, genMembership_7 (a := (a : ℂ)⁻¹) t2 (hi (s τ)) (by rw [map_inv₀]; exact a4Impl τ)
        (by rw [map_inv₀, inv_inv]; exact (a3 τ).le), ?_⟩)
    exact (map_mul (s τ).mapMatrix _ _).symm.trans (by rw [(powIdentityCharZero c.1 a0).2, map_one])
  have key : ∀ b z (k : ℤ), z ≠ 0 → |k| ≤ 1 → mvPolynomialInProof_5 ℂ g *ᵥ z = b • z → ad D.L ℂ (prodMemF x (.refl ℂ)) *ᵥ z = (k : ℂ) • z →
      b ∈ K ∧ v.ν (b * mapDomainEqDegree k / 2 - 1) < 1 := fun b z k z0 k1Impl e1 e2 => by
    obtain ⟨u, ⟨u1 : mvPolynomialInProof_5 ℂ g *ᵥ u = b • u, wittVector : _ *ᵥ u = (k : ℂ) • u⟩, u0, f⟩ := symInProof (F := fun τ => ad D.L ℂ (prodMemF x (s τ)))
      (fun τ => mulIdentity_400 c.1 _) (fun _ _ => mulIdentity_837 c (mvPolynomialIsHomogeneous_2 c _) (mvPolynomialIsHomogeneous_2 c _)) Finset.univ.toList
      (V := mvPolynomialSubring (mvPolynomialInProof_5 ℂ g) b ⊓ mvPolynomialSubring (ad D.L ℂ (prodMemF x (.refl ℂ))) k) (fun τ w m => ⟨mulVecMulVecMulVecSmulMem_5 (mvPolynomialIdentity_219 g1.2.2 g2 _) _ w m.1,
        mulVecMulVecMulVecSmulMem_5 (mulIdentity_837 c (mvPolynomialIsHomogeneous_2 c _) (mvPolynomialIsHomogeneous_2 c _)) _ w m.2⟩) ⟨e1, e2⟩ z0
    choose κ realInProof_50 hPowEqMulLeMulLeft using fun τ => f τ (Finset.mem_toList.2 (Finset.mem_univ τ))
    rw [mvPolynomialInProof_5, continuousLinearMapInProof, Function.comp_def, prodIdentity_196 fun τ => addMulVecSubMulVecEq_2 a (s τ) (hPowEqMulLeMulLeft τ), Finset.prod_map_toList] at u1
    obtain rfl := smul_left_injective ℂ u0 u1
    rw [← show prodMemF x (s 1) = prodMemF x (.refl ℂ) from funext fun i => hs 1 ⟨_, mul_mem matrixInProof_172 (cardBound_4 i)⟩, hPowEqMulLeMulLeft] at wittVector
    obtain rfl := Int.cast_injective (smul_left_injective ℂ u0 wittVector)
    simp only [hs]
    refine ⟨prod_mem fun τ _ => ?_, ?_⟩
    · have := (τ a).2
      obtain e | e | e := c3Impl (realInProof_50 τ) <;> simp [subMemSubmodule, e]
    · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ 1), mul_assoc, show (((1 : K ≃ₐ[ℚ] K) a : K) : ℂ) = 2 * (a / 2) by
        simp; ring, (mulIdentity_477 v a1 k1Impl).2, mul_left_comm, mul_div_cancel_left₀ _ two_ne_zero]
      exact mulLtOne_17 v (Finset.prod_induction _ (fun w => v.ν (w - 1) < 1) (fun _ _ => mulLtOne_17 v) (by simp) fun τ m =>
        (mulIdentity_477 v (a2 τ (Finset.ne_of_mem_erase m)) (realInProof_50 τ)).1) (mulIdentity_477 v a1 k1Impl).1
  have ex : ∀ b ∈ rtImpl g, b ∈ K ∧ ∃ k, |k| ≤ 1 ∧ v.ν (b * mapDomainEqDegree k / 2 - 1) < 1 := fun b m =>
    let ⟨_, z0, e⟩ := iffMinpolyRootSet.1 m
    let ⟨u, u1, u0, k, k1Impl, k2Impl⟩ := uDistinct (mulIdentity_400 c.1 _) (mulVecMulVecMulVecSmulMem_5 (mvPolynomialIdentity_219 g1.2.2 g2 (.refl ℂ)) b) e z0
    (key b u k u0 k1Impl u1 k2Impl).imp_right fun w => ⟨k, k1Impl, w⟩
  refine ⟨g, existsCoprime v c.1 g1 g2 m1 prodEqMul maxLeMaxRightMap, g2,
    fun b => Classical.epsilon fun k => |k| ≤ 1 ∧ v.ν (b * mapDomainEqDegree k / 2 - 1) < 1, fun z b => wt (mulIdentity_400 c.1 (.refl ℂ))
      (mvPolynomialIdentity_219 g1.2.2 g2 _) fun u k u0 k1Impl e1 e2 => ?_, fun b m => ⟨o.2 b (ex b m).1, fun b' m' => ?_⟩⟩
  · have := Classical.epsilon_spec (ex b (iffMinpolyRootSet.2 ⟨u, u0, e1⟩)).2
    exact kIdentity_16 v mulVecAddMulVecSmul k1Impl this.1 (key b u k u0 k1Impl e1 e2).2 this.2 (by simp)
  · have := Classical.epsilon_spec (ex b m).2
    have t' := Classical.epsilon_spec (ex b' m').2
    exact kIdentity_16 v mulVecAddMulVecSmul this.1 t'.1 this.2 t'.2
end PureShimura.IdealMvPolynomialCondition_12
