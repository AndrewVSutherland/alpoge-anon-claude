import Mathlib
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubgroupZModModelCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius
open Matrix Dt
open Top (dualNumber)
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction)
open PadicFrobenius (DetTopCondition_2 DetTopCondition)


theorem linearIndependentGt_25 {n : ℕ} {ι : Type} (v : ι → MatrixMvPolynomialCondition n ℚ) (hvImpl : LinearIndependent ℚ v) :
    LinearIndependent ℂ (fun i => fun k => ((v i k : ℚ) : ℂ)) := by
  rw [linearIndependent_iff'] at hvImpl ⊢
  intro s g hg i hi
  by_contra hNeInProof
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ ℂ, φ (g i) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hNeInProof ((Module.forall_dual_apply_eq_zero_iff ℚ (g i)).1 h)
  refine hφ (hvImpl s (fun j => φ (g j)) ?_ i hi)
  funext k
  have hk := congrFun hg k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
  have h2 := congrArg φ hk
  rw [map_sum, map_zero] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (g j), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem finrankLeN_3 {n : ℕ} (A : FlipCondition n ℂ) (S : Finset ℂ) :
    ∑ b ∈ S, Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) b) ≤ n := by
  classical
  have hind : iSupIndep fun b : S => Module.End.eigenspace (Matrix.toLin' A) (b : ℂ) :=
    (Module.End.eigenspaces_iSupIndep (Matrix.toLin' A)).comp Subtype.val_injective
  have hinj := hind.dfinsupp_lsum_injective
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at hle
  have e : Module.finrank ℂ (Π₀ b : S, (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ))) =
      ∑ b : S, Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ)) :=
    Module.finrank_directSum ℂ fun b : S => (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ))
  rw [e, Finset.sum_coe_sort S (fun b => Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) b))] at hle
  exact hle

theorem existsCast_2 {n : ℕ} (δ : FlipCondition n ℚ) {b : ℂ} (hb : b ∈ (minpoly ℚ δ).rootSet ℂ) :
    ∃ z : MatrixMvPolynomialCondition n ℂ, z ≠ 0 ∧ δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z := by
  have oneLeExpExp : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).IsRoot b := by
    rw [Polynomial.mem_rootSet] at hb
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hb.2
  obtain ⟨q, hq⟩ := Matrix.minpoly_dvd_charpoly δ
  have hc : (δ.map (Rat.castHom ℂ)).charpoly.IsRoot b := by
    rw [Matrix.charpoly_map, hq, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul]
    rw [show algebraMap ℚ ℂ = Rat.castHom ℂ from rfl] at oneLeExpExp
    rw [oneLeExpExp.eq_zero, zero_mul]
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hc
  obtain ⟨z, hz0Impl, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hc
  refine ⟨z, hz0Impl, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hz
  have hs : (Matrix.scalar (Fin n) b) *ᵥ z = b • z := by
    ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  rw [hs] at hz
  exact hz.symm

theorem bMemMinpoly {n : ℕ} (δ : FlipCondition n ℚ) {b : ℂ} {z : MatrixMvPolynomialCondition n ℂ} (hz0Impl : z ≠ 0)
    (hz : δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z) : b ∈ (minpoly ℚ δ).rootSet ℂ := by
  have hpowImpl : ∀ k : ℕ, (δ.map (Rat.cast : ℚ → ℂ)) ^ k *ᵥ z = b ^ k • z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hz, smul_smul, pow_succ]
  have logHeightLeFinrank : ∀ P : Polynomial ℚ, (Polynomial.aeval (δ.map (Rat.cast : ℚ → ℂ)) P) *ᵥ z = (Polynomial.aeval b P) • z := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add, Matrix.add_mulVec, hP, hQ, add_smul]
    | monomial k r =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Matrix.mulVec_mulVec, hpowImpl, Matrix.mulVec_smul]
      rw [show (algebraMap ℚ (FlipCondition n ℂ)) r = (r : ℂ) • (1 : FlipCondition n ℂ) by
        rw [Algebra.algebraMap_eq_smul_one]; rw [← Rat.cast_smul_eq_qsmul ℂ]]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
      simp [mul_comm]
  have hA : Polynomial.aeval (δ.map (Rat.cast : ℚ → ℂ)) (minpoly ℚ δ) = 0 := by
    have := minpoly.aeval ℚ δ
    have h2 := congrArg (Rat.castHom ℂ).mapMatrix this
    rw [map_zero] at h2
    rw [← h2]
    exact (Polynomial.aeval_algHom_apply (AlgHom.mapMatrix (Algebra.ofId ℚ ℂ)) δ (minpoly ℚ δ)).trans rfl
  have := logHeightLeFinrank (minpoly ℚ δ)
  rw [hA, Matrix.zero_mulVec] at this
  have h0 : Polynomial.aeval b (minpoly ℚ δ) = 0 := by
    by_contra h
    exact hz0Impl (by simpa [h] using this.symm)
  exact (Polynomial.mem_rootSet).2 ⟨minpoly.ne_zero (Matrix.isIntegral δ), h0⟩

theorem castInProof_50 {n : ℕ} (δ : FlipCondition n ℚ) (v : MatrixMvPolynomialCondition n ℚ) :
    δ.map (Rat.cast : ℚ → ℂ) *ᵥ (fun k => ((v k : ℚ) : ℂ)) = fun k => (((δ *ᵥ v) k : ℚ) : ℂ) := by
  ext k; simp [Matrix.mulVec, dotProduct]

theorem submoduleIdentity_262 {n : ℕ} (δ : FlipCondition n ℚ) (𝔱 : CoeffConstantZeroCondition n) (h1 : ∀ a ∈ 𝔱, δ *ᵥ a = a) (hsep : (minpoly ℚ δ).Separable)
    (hdegImpl : n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱) :
    (∀ b : ℂ, b ≠ 1 → ∀ z z' : MatrixMvPolynomialCondition n ℂ, z ≠ 0 → δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z →
      δ.map (Rat.cast : ℚ → ℂ) *ᵥ z' = b • z' → ∃ c : ℂ, z' = c • z) ∧
    (∀ z : MatrixMvPolynomialCondition n ℂ, δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = z →
      z ∈ Submodule.span ℂ ((fun a : MatrixMvPolynomialCondition n ℚ => fun k => ((a k : ℚ) : ℂ)) '' (𝔱 : Set (MatrixMvPolynomialCondition n ℚ)))) := by
  classical
  set A := δ.map (Rat.cast : ℚ → ℂ) with hA
  set E : ℂ → Submodule ℂ (MatrixMvPolynomialCondition n ℂ) := fun b => Module.End.eigenspace (Matrix.toLin' A) b with hE
  have powIff_10 : ∀ b z, z ∈ E b ↔ A *ᵥ z = b • z := fun b z => by
    simp [E, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  set R := ((minpoly ℚ δ).rootSet ℂ).toFinset with hInsertNotMem
  have hR : R.card = (minpoly ℚ δ).natDegree := by
    rw [Set.toFinset_card]; exact Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have hpos : ∀ b ∈ R, 1 ≤ Module.finrank ℂ (E b) := fun b hb => by
    obtain ⟨z, hz0Impl, hz⟩ := existsCast_2 δ (Set.mem_toFinset.1 hb)
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨z, (powIff_10 b z).2 hz⟩, by simpa using hz0Impl⟩
  have hgeImpl : ∀ s ⊆ R, s.card ≤ ∑ b ∈ s, Module.finrank ℂ (E b) := fun s hs => by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun b hb => hpos b (hs hb)
  set w := fun i : Fin (Module.finrank ℚ 𝔱) => fun k => ((((Module.finBasis ℚ 𝔱 i : 𝔱) : MatrixMvPolynomialCondition n ℚ) k : ℚ) : ℂ) with hw
  have hwi : LinearIndependent ℂ w :=
    linearIndependentGt_25 _ ((Module.finBasis ℚ 𝔱).linearIndependent.map' 𝔱.subtype (Submodule.ker_subtype 𝔱))
  set submoduleAddSubmonoid := Submodule.span ℂ (Set.range w) with submoduleSpanInProof_60
  have hSp : Module.finrank ℂ submoduleAddSubmonoid = Module.finrank ℚ 𝔱 := by rw [finrank_span_eq_card hwi, Fintype.card_fin]
  have hSubmoduleIdentity_107 : submoduleAddSubmonoid ≤ E 1 := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, powIff_10, one_smul, hw]
    simp only
    rw [castInProof_50, h1 _ (Module.finBasis ℚ 𝔱 i).2])
  have hcountImpl : Module.finrank ℂ (E 1) + ∑ b ∈ R.erase 1, Module.finrank ℂ (E b) ≤ n := by
    have := finrankLeN_3 A (insert 1 (R.erase 1))
    rw [Finset.sum_insert (Finset.notMem_erase 1 R)] at this
    exact this
  have hcard : (minpoly ℚ δ).natDegree - 1 ≤ (R.erase 1).card := by
    have := Finset.pred_card_le_card_erase (s := R) (a := 1); omega
  have hEraseIdentity := hgeImpl (R.erase 1) (Finset.erase_subset 1 R)
  have hFinrankEqSubmodule_2 : Module.finrank ℚ 𝔱 ≤ Module.finrank ℂ (E 1) := hSp ▸ Submodule.finrank_mono hSubmoduleIdentity_107
  constructor
  · intro b hb z z' hz0Impl hz hz'
    have finiteIndexInProof_16 : b ∈ R.erase 1 := Finset.mem_erase.2 ⟨hb, Set.mem_toFinset.2 (bMemMinpoly δ hz0Impl hz)⟩
    have hle1 : Module.finrank ℂ (E b) ≤ 1 := by
      by_contra hlt
      have h2 : 2 ≤ Module.finrank ℂ (E b) := by omega
      have h3 := hgeImpl ((R.erase 1).erase b) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      have h4 := Finset.add_sum_erase (R.erase 1) (fun c => Module.finrank ℂ (E c)) finiteIndexInProof_16
      have h5 := Finset.card_erase_add_one finiteIndexInProof_16
      omega
    have h1Impl : Module.finrank ℂ (E b) = 1 := le_antisymm hle1 (hpos b (Finset.mem_of_mem_erase finiteIndexInProof_16))
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨z, (powIff_10 b z).2 hz⟩ : E b) (by simpa using hz0Impl)).1 h1Impl
      ⟨z', (powIff_10 b z').2 hz'⟩
    refine ⟨c, ?_⟩
    have := congrArg Subtype.val hc
    simpa using this.symm
  · intro z hz
    have hE1 : Module.finrank ℂ (E 1) ≤ Module.finrank ℚ 𝔱 := by omega
    have heq : submoduleAddSubmonoid = E 1 := Submodule.eq_of_le_of_finrank_le hSubmoduleIdentity_107 (by rw [hSp]; exact hE1)
    have hz1Impl : z ∈ E 1 := (powIff_10 1 z).2 (by rw [one_smul]; exact hz)
    rw [← heq] at hz1Impl
    refine Submodule.span_mono ?_ hz1Impl
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (Module.finBasis ℚ 𝔱 i).2, rfl⟩

theorem addIdentity_735 {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R] (x y : MatrixMvPolynomialCondition n R) (r : R) :
    ad L R (x + y) = ad L R x + ad L R y ∧ ad L R (r • x) = r • ad L R x := by
  constructor
  · simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem matrixMulVecEq_9 {n : ℕ} (L : LieLattice n) (b a : MatrixMvPolynomialCondition n ℚ) :
    ad L ℝ (isAdicCompleteIdeal b) *ᵥ isAdicCompleteIdeal a = isAdicCompleteIdeal (ad L ℚ b *ᵥ a) := by
  ext i
  simp only [isAdicCompleteIdeal, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]

theorem valueEqZero_777 {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} {x : MatrixMvPolynomialCondition D.n ℝ} (hm : DetTopCondition_2 D 𝔱 x) {z : MatrixMvPolynomialCondition D.n ℝ} (hz : z ∈ submoduleInProof_2 𝔱) :
    ad D.L ℝ x *ᵥ z = 0 := by
  have hx := hm.1.2.2
  have base : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℝ (isAdicCompleteIdeal b) *ᵥ isAdicCompleteIdeal a = 0 := fun a ha b hb => by
    rw [matrixMulVecEq_9, (hm.2 a).1 ha b hb]; ext; simp [isAdicCompleteIdeal]
  have integralBoundEqMin : ∀ a ∈ 𝔱, ∀ y ∈ submoduleInProof_2 𝔱, ad D.L ℝ y *ᵥ isAdicCompleteIdeal a = 0 := fun a ha y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨b, hb, rfl⟩ := hy; exact base a ha b hb
    | zero => simp [ad]
    | add y y' _ _ h h' => rw [(addIdentity_735 D.L ℝ y y' 1).1, Matrix.add_mulVec, h, h', add_zero]
    | smul r y _ h => rw [(addIdentity_735 D.L ℝ y y r).2, Matrix.smul_mulVec, h, smul_zero]
  have step1Impl : ∀ a ∈ 𝔱, ad D.L ℝ x *ᵥ isAdicCompleteIdeal a = 0 := fun a ha => integralBoundEqMin a ha x hx
  clear hm
  induction hz using Submodule.span_induction with
  | mem y hy => obtain ⟨a, ha, rfl⟩ := hy; exact step1Impl a ha
  | zero => simp
  | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h', add_zero]
  | smul r y _ h => rw [Matrix.mulVec_smul, h, smul_zero]

theorem valueEqZero_515 {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} {x : MatrixMvPolynomialCondition D.n ℝ} (hm : DetTopCondition_2 D 𝔱 x) : D.sd x = 0 := by
  have hx := hm.1
  have hle : D.subDep x ≤ 𝔱 := sInf_le ⟨hx.2.1, hx.2.2⟩
  have hrs : submoduleInProof_2 (D.subDep x) ≤ submoduleInProof_2 𝔱 := Submodule.span_mono (Set.image_mono hle)
  have hpts : x ∈ pts D.L := connectedComponentIn_subset _ _ hx.1
  have hbot : submoduleInProof_2 (D.subDep x) ⊓ D.pp x = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hz1Impl, hz2⟩
    obtain ⟨w, rfl⟩ := hz2
    have h0 : ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w) = 0 := valueEqZero_777 hm (hrs hz1Impl)
    have e : (ad D.L ℝ x).mulVecLin w = -((ad D.L ℝ x) *ᵥ (ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w))) := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_two, ← pow_succ, hpts.1,
        Matrix.neg_mulVec, neg_neg]
    rw [Submodule.mem_bot, e, h0, Matrix.mulVec_zero, neg_zero]
  unfold Dt.sd Dt.minpolyIdentity
  rw [hbot, finrank_bot, Nat.zero_div]

theorem matrixEqX_7 {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} {x : MatrixMvPolynomialCondition D.n ℝ} (hm : DetTopCondition_2 D 𝔱 x) {δ : FlipCondition D.n ℚ} (hδ : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    matrixInProof_3.algebraicIndependentEqZero δ x = x := by
  have hx := hm.1.2.2
  show δ.map (Rat.cast : ℚ → ℝ) *ᵥ x = x
  clear hm
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    have e : δ.map (Rat.cast : ℚ → ℝ) *ᵥ isAdicCompleteIdeal a = isAdicCompleteIdeal (δ *ᵥ a) := by ext i; simp [isAdicCompleteIdeal, Matrix.mulVec, dotProduct]
    rw [e, hδ a ha]
  | zero => simp
  | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h']
  | smul r y _ h => rw [Matrix.mulVec_smul, h]


theorem oneBound_197 {ν : AbsoluteValue ℂ ℝ} (sumLeMul : IsNonarchimedean ν) {b : ℂ} (hb : IsIntegral ℤ b) : ν b ≤ 1 := by
  by_contra h
  have h1 : 1 < ν b := not_le.1 h
  have hz : ∀ c : ℤ, ν c ≤ 1 := fun c => sumLeMul.apply_intCast_le_one (by simp) (map_one ν) (fun a => map_neg_eq_map ν a)
  obtain ⟨P, hm, hP⟩ := hb
  have hn : 0 < P.natDegree := by
    by_contra h0
    have h0Impl : P.natDegree = 0 := by omega
    have hc := hm.coeff_natDegree
    rw [h0Impl] at hc
    have hP1 : P = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0Impl, hc, map_one]
    rw [hP1] at hP
    simp at hP
  have e : (P.aeval b) = 0 := by simpa [Polynomial.aeval_def] using hP
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at e
  have e2 : b ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i • b ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact e
  obtain ⟨i, hi, hle⟩ := sumLeMul.finset_image_add_of_nonempty (Finset.nonempty_range_iff.2 hn.ne')
    (g := fun i => P.coeff i • b ^ i)
  have hi' : i < P.natDegree := Finset.mem_range.1 hi
  have h3 : ν (P.coeff i • b ^ i) ≤ ν b ^ i := by
    rw [zsmul_eq_mul, map_mul, map_pow]
    calc ν (P.coeff i : ℂ) * ν b ^ i ≤ 1 * ν b ^ i := by gcongr; exact hz _
      _ = ν b ^ i := one_mul _
  have h4 : ν b ^ i < ν b ^ P.natDegree := pow_lt_pow_right₀ h1 hi'
  have h5 := congrArg ν e2
  rw [map_neg_eq_map, map_pow] at h5
  linarith

theorem oneIdentity_138 {p : ℕ} (v : MatrixSubmoduleArithmeticAction p) {m : ℕ} (hm : ¬ p ∣ m) : v.ν m = 1 := by
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd v.hp.1).2 hm
  have hg := Nat.gcd_eq_gcd_ab p m
  rw [hcop] at hg
  have e : (1 : ℂ) = (p : ℂ) * (Nat.gcdA p m : ℂ) + (m : ℂ) * (Nat.gcdB p m : ℂ) := by exact_mod_cast hg
  have hz : ∀ c : ℤ, v.ν c ≤ 1 := fun c =>
    v.sumLeMul.apply_intCast_le_one (by simp) (map_one v.ν) (fun a => map_neg_eq_map v.ν a)
  have mulRightInProof : v.ν m ≤ 1 := by exact_mod_cast hz m
  have hp1 : v.ν p < 1 := by
    rw [v.hp.2]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.hp.1.one_lt)
  have h1 := v.sumLeMul ((p : ℂ) * (Nat.gcdA p m : ℂ)) ((m : ℂ) * (Nat.gcdB p m : ℂ))
  rw [← e, map_one, map_mul, map_mul] at h1
  have ha := hz (Nat.gcdA p m)
  have hb := hz (Nat.gcdB p m)
  refine le_antisymm mulRightInProof ?_
  rcases le_max_iff.1 h1 with h | h
  · exfalso
    have : v.ν p * v.ν (Nat.gcdA p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (v.ν.nonneg _) ha) hp1
    linarith
  · by_contra hlt
    have : v.ν m * v.ν (Nat.gcdB p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (v.ν.nonneg _) hb) (not_le.1 hlt)
    linarith

theorem isIntegralPos_4 {z : ℂ} (hz : IsIntegral ℚ z) : ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : ℂ) * z) := by
  obtain ⟨y, hy0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hz.isAlgebraic).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, ?_⟩
  rw [zsmul_eq_mul] at hy
  rcases Int.natAbs_eq y with h | h
  · rw [h] at hy; simpa using hy
  · rw [h] at hy
    have := hy.neg
    simpa using this


open SubgroupZModCondition (isAlgebraicIff)

theorem aIdentity_104 {p : ℕ} {v : MatrixSubmoduleArithmeticAction p} {k : dualNumber} (h : One v k) : ∀ a ∈ k, v.σ a = a := by
  intro a ha
  have hle : ∀ ε : ℝ, 0 < ε → v.ν (v.σ a - a) < ε := by
    intro ε hε
    obtain ⟨q, hq⟩ := h.2 a ha ε hε
    have e1 : v.σ a - a = v.σ (a - q) + -(a - q) := by rw [map_sub, map_ratCast]; ring
    rw [e1]
    calc v.ν (v.σ (a - q) + -(a - q)) ≤ max (v.ν (v.σ (a - q))) (v.ν (-(a - q))) := v.sumLeMul _ _
      _ < ε := by rw [(v.fr _).1, map_neg_eq_map, max_self]; exact hq
  have h0 : v.ν (v.σ a - a) = 0 := by
    by_contra hNeInProof
    exact lt_irrefl _ (hle _ (lt_of_le_of_ne (v.ν.nonneg _) (Ne.symm hNeInProof)))
  exact sub_eq_zero.1 (v.ν.eq_zero.1 h0)

theorem denEqOne_4 (r : ℚ) {d : ℕ} (h : r.den ∣ d) : ((d : ℚ) * r).den = 1 := by
  obtain ⟨t, rfl⟩ := h
  have e : ((r.den * t : ℕ) : ℚ) * r = ((t * r.num : ℤ) : ℚ) := by
    push_cast; rw [← Rat.mul_den_eq_num]; ring
  rw [e]; exact Rat.den_intCast _

theorem comapIdentityIdentity_67 {n : ℕ} (A : FlipCondition n ℝ) (v : MatrixMvPolynomialCondition n ℝ) :
    A.map (fun r : ℝ => (r : ℂ)) *ᵥ comapIdentity v = comapIdentity (A *ᵥ v) := by
  ext i; simp [comapIdentity, Matrix.mulVec, dotProduct]

theorem comapIdentityIdentity_61 {n : ℕ} (L : LieLattice n) (x : MatrixMvPolynomialCondition n ℝ) :
    ad L ℂ (comapIdentity x) = (ad L ℝ x).map (fun r : ℝ => (r : ℂ)) := by
  ext i j; simp [ad, comapIdentity, Matrix.sum_apply]

theorem castInProof_79 {n : ℕ} (L : LieLattice n) (a : MatrixMvPolynomialCondition n ℚ) :
    ad L ℝ (isAdicCompleteIdeal a) = (ad L ℚ a).map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [ad, isAdicCompleteIdeal, Matrix.sum_apply]

theorem matrixCast_18 {n : ℕ} (δ : FlipCondition n ℚ) :
    matrixInProof_3.idealEqFinrank δ = (δ.map (Rat.cast : ℚ → ℝ)).map (fun r : ℝ => (r : ℂ)) := by
  ext i j; simp [matrixInProof_3.idealEqFinrank]

theorem matrixMulVecEq_3 {n : ℕ} (B : FlipCondition n ℤ) (v : MatrixMvPolynomialCondition n ℤ) : isAlgebraicIff B *ᵥ zeroLocusGt v = zeroLocusGt (B *ᵥ v) := by
  ext i; simp [isAlgebraicIff, zeroLocusGt, Matrix.mulVec, dotProduct]

theorem castInProof_85 {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} {x : MatrixMvPolynomialCondition D.n ℝ} (hm : DetTopCondition_2 D 𝔱 x) {δ : FlipCondition D.n ℚ}
    (hH : ∀ a, δ * ad D.L ℚ a = ad D.L ℚ (δ *ᵥ a) * δ) (hδ : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    δ.map (Rat.cast : ℚ → ℝ) * ad D.L ℝ x = ad D.L ℝ x * δ.map (Rat.cast : ℚ → ℝ) := by
  have hx := hm.1.2.2
  clear hm
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (hH a)
    rw [map_mul, map_mul, hδ a ha] at h2
    rw [castInProof_79]; exact h2
  | zero => simp [ad]
  | add y y' _ _ h h' => rw [(addIdentity_735 D.L ℝ y y' 1).1, Matrix.mul_add, Matrix.add_mul, h, h']
  | smul r y _ h => rw [(addIdentity_735 D.L ℝ y y r).2, Matrix.mul_smul, Matrix.smul_mul, h]

theorem comapIdentityIdentity_42 {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} {x : MatrixMvPolynomialCondition D.n ℝ} (hm : DetTopCondition_2 D 𝔱 x) {δ₀ : FlipCondition D.n ℚ} (hs : SubmoduleLiftCondition D 𝔱 δ₀) :
    ∃ wt : ℂ → ℤ, ∀ z b, matrixInProof_3.idealEqFinrank δ₀ *ᵥ z = b • z → ad D.L ℂ (Complex.I • comapIdentity x) *ᵥ z = (wt b : ℂ) • z := by
  classical
  obtain ⟨⟨hconstInProof, -, hfix⟩, -, hsep, hdegImpl⟩ := hs
  have hL := submoduleIdentity_262 δ₀ 𝔱 hfix hsep hdegImpl
  have hI : ∀ z, ad D.L ℂ (Complex.I • comapIdentity x) *ᵥ z = Complex.I • (ad D.L ℂ (comapIdentity x) *ᵥ z) := fun z => by
    rw [(addIdentity_735 D.L ℂ (comapIdentity x) (comapIdentity x) Complex.I).2, Matrix.smul_mulVec]
  have hcomm : matrixInProof_3.idealEqFinrank δ₀ * ad D.L ℂ (comapIdentity x) = ad D.L ℂ (comapIdentity x) * matrixInProof_3.idealEqFinrank δ₀ := by
    have h2 := congrArg Complex.ofRealHom.mapMatrix (castInProof_85 hm hconstInProof.1 hfix)
    rw [map_mul, map_mul] at h2
    rw [comapIdentityIdentity_61, matrixCast_18]; exact h2
  have hA3 : ad D.L ℂ (comapIdentity x) ^ 3 = -ad D.L ℂ (comapIdentity x) := by
    have hpts : x ∈ pts D.L := connectedComponentIn_subset _ _ hm.1.1
    have h2 := congrArg Complex.ofRealHom.mapMatrix hpts.1
    rw [map_pow, map_neg] at h2
    rw [comapIdentityIdentity_61]; exact h2
  have h1 : ∀ z, matrixInProof_3.idealEqFinrank δ₀ *ᵥ z = z → ad D.L ℂ (comapIdentity x) *ᵥ z = 0 := fun z hz => by
    have hspImpl := hL.2 z hz
    clear hz
    induction hspImpl using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      show ad D.L ℂ (comapIdentity x) *ᵥ (fun k => ((a k : ℚ) : ℂ)) = 0
      have e : (fun k => ((a k : ℚ) : ℂ)) = comapIdentity (isAdicCompleteIdeal a) := by ext; simp [comapIdentity, isAdicCompleteIdeal]
      rw [e, comapIdentityIdentity_61, comapIdentityIdentity_67, valueEqZero_777 hm (Submodule.subset_span ⟨a, ha, rfl⟩)]
      ext; simp [comapIdentity]
    | zero => simp
    | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h', add_zero]
    | smul r y _ h => rw [Matrix.mulVec_smul, h, smul_zero]
  have key : ∀ b : ℂ, b ≠ 1 → ∀ z : MatrixMvPolynomialCondition D.n ℂ, z ≠ 0 → matrixInProof_3.idealEqFinrank δ₀ *ᵥ z = b • z →
      ∃ k : ℤ, Complex.I • (ad D.L ℂ (comapIdentity x) *ᵥ z) = (k : ℂ) • z := by
    intro b hb z hz0Impl hz
    set A := ad D.L ℂ (comapIdentity x) with hA
    have mvPolynomialCastRingHom_6 : matrixInProof_3.idealEqFinrank δ₀ *ᵥ (A *ᵥ z) = b • (A *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul]
    obtain ⟨l, hl⟩ := hL.1 b hb z (A *ᵥ z) hz0Impl hz mvPolynomialCastRingHom_6
    have e3Impl : A ^ 3 *ᵥ z = A *ᵥ (A *ᵥ (A *ᵥ z)) := by
      simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h3 : A ^ 3 *ᵥ z = (l * l * l) • z := by
      rw [e3Impl, hl, Matrix.mulVec_smul, hl, smul_smul, Matrix.mulVec_smul, hl, smul_smul]
    have h3Impl : A ^ 3 *ᵥ z = (-l) • z := by rw [hA3, Matrix.neg_mulVec, hl, neg_smul]
    have realInProof_36 : l * l * l = -l := smul_left_injective ℂ hz0Impl (h3.symm.trans h3Impl)
    have hk : ∃ k : ℤ, Complex.I * l = k := by
      have h4 : l * (l ^ 2 + 1) = 0 := by linear_combination realInProof_36
      rcases mul_eq_zero.1 h4 with h | h
      · exact ⟨0, by rw [h]; simp⟩
      · have h5 : (Complex.I * l - 1) * (Complex.I * l + 1) = 0 := by
          linear_combination (-1 : ℂ) * h + l ^ 2 * Complex.I_sq
        rcases mul_eq_zero.1 h5 with h6Impl | h6Impl
        · exact ⟨1, by push_cast; linear_combination h6Impl⟩
        · exact ⟨-1, by push_cast; linear_combination h6Impl⟩
    obtain ⟨k, hk⟩ := hk
    exact ⟨k, by rw [hl, smul_smul, hk]⟩
  have hallImpl : ∀ b : ℂ, ∃ k : ℤ, ∀ z, matrixInProof_3.idealEqFinrank δ₀ *ᵥ z = b • z →
      Complex.I • (ad D.L ℂ (comapIdentity x) *ᵥ z) = (k : ℂ) • z := by
    intro b
    by_cases hb : b = 1
    · refine ⟨0, fun z hz => ?_⟩
      rw [h1 z (by rw [hz, hb, one_smul]), smul_zero]; simp
    · by_cases hex : ∃ z₀ : MatrixMvPolynomialCondition D.n ℂ, z₀ ≠ 0 ∧ matrixInProof_3.idealEqFinrank δ₀ *ᵥ z₀ = b • z₀
      · obtain ⟨z₀, hz₀, hEigenspace_2⟩ := hex
        obtain ⟨k, hk⟩ := key b hb z₀ hz₀ hEigenspace_2
        refine ⟨k, fun z hz => ?_⟩
        obtain ⟨c, hc⟩ := hL.1 b hb z₀ z hz₀ hEigenspace_2 hz
        rw [hc, Matrix.mulVec_smul, smul_comm Complex.I c, hk, smul_comm c]
      · refine ⟨0, fun z hz => ?_⟩
        by_cases hz0Impl : z = 0
        · simp [hz0Impl]
        · exact absurd ⟨z, hz0Impl, hz⟩ hex
  choose wt hwt using hallImpl
  exact ⟨wt, fun z b hz => by rw [hI]; exact hwt b z hz⟩

theorem matrixInProof_613 (D : Dt) : matrixInProof_3.DenEqvCondition D D 1 1 := by
  have h1 : (1 : FlipCondition D.n ℚ).map (Rat.cast : ℚ → ℝ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  refine ⟨one_pos, ⟨fun a => by simp, fun y hy => by rw [h1, Matrix.one_mulVec]; exact hy⟩, 1,
    ⟨fun a => by simp, fun y hy => by rw [h1, Matrix.one_mulVec]; exact hy⟩, Matrix.mul_one 1, Matrix.mul_one 1,
    fun i j => ⟨?_, ?_⟩⟩
  · rw [Nat.cast_one, one_mul, Matrix.one_apply]; split_ifs <;> simp
  · rw [Nat.cast_one, one_mul, Matrix.one_apply]; split_ifs <;> simp

theorem intermediateFieldAdjoin_23 : SubringConditionCondition_2 := by
  intro hTendstoEqBy hIsSeparableEqBy memRootSet_2 memRootSet memRootSet_3 S hCardEqMono D hInrIdentity
  classical
  obtain ⟨g, c, ζ, hζ, hE⟩ := hCardEqMono D hInrIdentity
  obtain ⟨c₁, -, hF⟩ := memRootSet_3 D (S.C D) g hInrIdentity
  refine ⟨IntermediateField.adjoin ℚ {ζ}, IntermediateField.adjoin.finiteDimensional hζ.isIntegral,
    fun 𝔱 x δ₀ hm hs => ?_⟩
  obtain ⟨⟨hconstInProof, hdetImpl, hfix⟩, -, -, -⟩ := id hs
  have hu : IsUnit δ₀.det := isUnit_iff_ne_zero.2 hdetImpl
  have hX : x ∈ D.X := hm.1.1
  have htrImpl : matrixInProof_3.algebraicIndependentEqZero δ₀ x = x := matrixEqX_7 hm hfix
  have hMulIdentity_16 : ∀ a, δ₀⁻¹ * ad D.L ℚ a = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := fun a => by
    have h := hconstInProof.1 (δ₀⁻¹ *ᵥ a)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h
    calc δ₀⁻¹ * ad D.L ℚ a = δ₀⁻¹ * (ad D.L ℚ a * δ₀) * δ₀⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = δ₀⁻¹ * (δ₀ * ad D.L ℚ (δ₀⁻¹ *ᵥ a)) * δ₀⁻¹ := by rw [h]
      _ = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := by
          rw [← Matrix.mul_assoc δ₀⁻¹ δ₀, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hx1 : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by
    have h : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := htrImpl
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (Matrix.nonsing_inv_mul δ₀ hu)
    rw [map_mul, map_one] at h2
    have h2' : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) * δ₀.map (Rat.cast : ℚ → ℝ) = 1 := h2
    calc δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x
        = δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ (δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x) := by rw [h]
      _ = x := by rw [Matrix.mulVec_mulVec, h2', Matrix.one_mulVec]
  have hCoeffAdd : D.Hom D δ₀⁻¹ :=
    (memRootSet_2 D x hX δ₀⁻¹ hMulIdentity_16 (Matrix.isUnit_nonsing_inv_det δ₀ hu).ne_zero hx1).1.2.2
  obtain ⟨d₀, hd₀, hdd⟩ : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ i j, (δ₀ i j).den ∣ d₀ ∧ (δ₀⁻¹ i j).den ∣ d₀ :=
    ⟨∏ i, ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      Nat.mul_pos (δ₀ i j).den_pos (δ₀⁻¹ i j).den_pos, fun i j =>
    ⟨(dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i))),
     (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i)))⟩⟩
  have hmult : ∀ y : ℂ, ∃ m : ℕ, 0 < m ∧ (IsIntegral ℚ y → IsIntegral ℤ ((m : ℂ) * y)) := fun y => by
    by_cases h : IsIntegral ℚ y
    · obtain ⟨m, hm0, hmi⟩ := isIntegralPos_4 h; exact ⟨m, hm0, fun _ => hmi⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose ddImpl hPowerSeriesIdentity_4 hmult_2 using hmult
  obtain ⟨P, hP, hNatDegreeLeN⟩ : ∃ P : ℕ, 0 < P ∧ ∀ b ∈ rtImpl δ₀, ∀ b' ∈ rtImpl δ₀, ddImpl (b - b')⁻¹ ∣ P := by
    refine ⟨∏ b ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset,
      ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, ddImpl (b - b')⁻¹,
      Finset.prod_pos fun b _ => Finset.prod_pos fun b' _ => hPowerSeriesIdentity_4 _, fun b hb b' hb' => ?_⟩
    exact (Finset.dvd_prod_of_mem (fun b' => ddImpl (b - b')⁻¹) ((Set.Finite.mem_toFinset _).2 hb')).trans
      (Finset.dvd_prod_of_mem (fun b => ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, ddImpl (b - b')⁻¹)
        ((Set.Finite.mem_toFinset _).2 hb))
  refine ⟨(c + c₁ + 1).factorial * d₀ * P, Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hd₀) hP,
    fun q w u hq hw hmarkImpl => ?_⟩
  have hqp : q.Prime := w.hp.1
  have : Fact q.Prime := ⟨hqp⟩
  have hNatDegreeBound : ∀ m, m ∣ (c + c₁ + 1).factorial * d₀ * P → ¬ q ∣ m := fun m hm' h => hq (h.trans hm')
  have hByIdentity_39 : c + c₁ + 1 < q := by
    by_contra hle
    exact hNatDegreeBound _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ((Nat.Prime.dvd_factorial hqp).2 (by omega))
  have hk1Impl : One w (IntermediateField.adjoin ℚ {ζ}) := ⟨hw.1, fun a ha => hw.2 a
    ((le_sup_left : IntermediateField.adjoin ℚ {ζ} ≤
      IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (rtImpl δ₀)) ha)⟩
  have hIntermediateFieldIdentity_6 : w.σ ζ = ζ := aIdentity_104 hk1Impl ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  obtain ⟨e, rfl, equivFinInProof_5⟩ := hE q w (by omega) hw.1 hIntermediateFieldIdentity_6
  have hstalk := hF q e equivFinInProof_5 (by omega)
  have updateInProof_19 : CoeffEvalCondition e x δ₀ := by
    obtain ⟨wt, hwt⟩ := comapIdentityIdentity_42 hm hs
    refine ⟨e.cm x hX (valueEqZero_515 hm), ⟨d₀, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2
      (hNatDegreeBound d₀ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))), hd₀, hconstInProof, δ₀⁻¹, hCoeffAdd, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_nonsing_inv _ hu, fun i j => ⟨denEqOne_4 _ (hdd i j).1, denEqOne_4 _ (hdd j i).2⟩⟩, htrImpl, wt, hwt,
      fun b hb => ⟨fun ε hε => hw.2 b ((le_sup_right : IntermediateField.adjoin ℚ (rtImpl δ₀) ≤
        IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (rtImpl δ₀))
          (IntermediateField.subset_adjoin ℚ (rtImpl δ₀) hb)) ε hε, fun b' hb' hlt => ?_⟩⟩
    by_cases hbbImpl : b = b'
    · rw [hbbImpl]
    · exfalso
      have hib : IsIntegral ℚ b := (show IsAlgebraic ℚ b from ⟨_, (Polynomial.mem_rootSet.1 hb).1, (Polynomial.mem_rootSet.1 hb).2⟩).isIntegral
      have hib' : IsIntegral ℚ b' := (show IsAlgebraic ℚ b' from ⟨_, (Polynomial.mem_rootSet.1 hb').1, (Polynomial.mem_rootSet.1 hb').2⟩).isIntegral
      have hint : IsIntegral ℚ (b - b')⁻¹ := (hib.sub hib').isAlgebraic.inv.isIntegral
      have h1 := oneBound_197 e.v.sumLeMul (hmult_2 _ hint)
      have h2 := oneIdentity_138 e.v (hNatDegreeBound _ ((hNatDegreeLeN b hb b' hb').trans (dvd_mul_left _ _)))
      rw [map_mul, h2, one_mul, map_inv₀] at h1
      have hpos : 0 < e.v.ν (b - b') := e.v.ν.pos (sub_ne_zero.2 hbbImpl)
      have := (inv_le_one₀ hpos).1 h1
      linarith
  obtain ⟨α, ⟨j, hLinearMapEqInfEqRight⟩, hαx, eqvInProof_55, equationInProof⟩ := hstalk x δ₀ updateInProof_19 x u hmarkImpl
  refine ⟨α, ⟨hLinearMapEqInfEqRight.2.1, ?_, ?_⟩, eqvInProof_55, fun z k a hz0Impl hzkImpl hza => ?_⟩
  · obtain ⟨-, -, β, -, hβα, -, -⟩ := hLinearMapEqInfEqRight
    intro h0
    have := congrArg Matrix.det hβα
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · intro a ha
    obtain ⟨m, hm0, hmdImpl⟩ : ∃ m : ℕ, 0 < m ∧ ∀ i, (a i).den ∣ m :=
      ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
        fun i => Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : MatrixMvPolynomialCondition D.n ℤ, zeroLocusGt a' = (m : ℚ) • a := by
      refine ⟨fun i => ((m : ℚ) * a i).num, ?_⟩
      funext i
      show ((((m : ℚ) * a i).num : ℤ) : ℚ) = ((m : ℚ) • a) i
      rw [Pi.smul_apply, smul_eq_mul]
      exact Rat.coe_int_num_of_den_eq_one (denEqOne_4 _ (hmdImpl i))
    have hkill : ad D.L ℝ x *ᵥ isAdicCompleteIdeal (zeroLocusGt a') = 0 := by
      rw [ha']; exact valueEqZero_777 hm (Submodule.subset_span ⟨_, 𝔱.smul_mem _ ha, rfl⟩)
    have hT := hTendstoEqBy D (S.C D) e.v.σ x u hmarkImpl a' hkill
    suffices hs' : α *ᵥ zeroLocusGt a' = zeroLocusGt a' by
      rw [ha', Matrix.mulVec_smul] at hs'
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hm0.ne') hs'
    funext i
    by_contra hNeInProof
    have hr : (α *ᵥ zeroLocusGt a') i - zeroLocusGt a' i ≠ 0 := sub_ne_zero.2 hNeInProof
    have hs0 : ((α *ᵥ zeroLocusGt a') i - zeroLocusGt a' i).num ≠ 0 := Rat.num_ne_zero.2 hr
    obtain ⟨r, maxInProof_116⟩ : ∃ r : ℚ, r = (α *ᵥ zeroLocusGt a') i - zeroLocusGt a' i := ⟨_, rfl⟩
    rw [← maxInProof_116] at hs0
    obtain ⟨M, hMdefImpl⟩ : ∃ M : ℕ, M = q * r.num.natAbs + 1 := ⟨_, rfl⟩
    have hM0Impl : 0 < M := by rw [hMdefImpl]; exact Nat.succ_pos _
    have hMq : M.Coprime q := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun h =>
      hqp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right q _)).1 (hMdefImpl ▸ h))))
    obtain ⟨jjImpl, A, hA⟩ := eqvInProof_55 M hM0Impl hMq
    obtain ⟨K1, hK1⟩ := hT M i hM0Impl
    have e1 := congrFun (congrArg (· *ᵥ zeroLocusGt a') hA) i
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, matrixMulVecEq_3, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e1
    have algebraMapInProof_176 : (((u M *ᵥ a') i : ℤ) : ℚ) - ((a' i : ℤ) : ℚ) = (M : ℚ) * K1 := by
      have := congrArg (Int.cast : ℤ → ℚ) hK1; push_cast [Pi.sub_apply] at this; exact this
    have hqr : (q : ℚ) ^ jjImpl * r = (M : ℚ) * ((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ jjImpl * K1) := by
      rw [maxInProof_116]
      have h0 : zeroLocusGt a' i = ((a' i : ℤ) : ℚ) := rfl
      have h2 : zeroLocusGt (u M *ᵥ a') i = (((u M *ᵥ a') i : ℤ) : ℚ) := rfl
      have h3 : zeroLocusGt (A *ᵥ a') i = (((A *ᵥ a') i : ℤ) : ℚ) := rfl
      rw [h2, h3] at e1
      rw [h0]
      linear_combination e1 + (q : ℚ) ^ jjImpl * algebraMapInProof_176
    have hZImpl : ((q : ℤ) ^ jjImpl * r.num : ℤ) = (M : ℤ) * (((A *ᵥ a') i + (q : ℤ) ^ jjImpl * K1) * r.den) := by
      have h4 : ((q : ℚ) ^ jjImpl * r.num : ℚ) = (M : ℚ) * (((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ jjImpl * K1) * r.den) := by
        rw [← Rat.mul_den_eq_num, ← mul_assoc, hqr]; ring
      exact_mod_cast h4
    have hRangeNotMem : M ∣ q ^ jjImpl * r.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 (Dvd.intro _ hZImpl.symm)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hNumEqPowRight : M ∣ r.num.natAbs := (hMq.pow_right jjImpl).dvd_of_dvd_mul_left hRangeNotMem
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hs0) hNumEqPowRight
    have h5 : r.num.natAbs ≤ q * r.num.natAbs := Nat.le_mul_of_pos_left _ hqp.pos
    have h6Impl : r.num.natAbs < M := by rw [hMdefImpl]; exact Nat.lt_succ_of_le h5
    exact absurd hle (not_le.2 h6Impl)
  · exact equationInProof 1 1 (Nat.coprime_one_left q) (matrixInProof_613 D)
      (by show (1 : FlipCondition D.n ℚ).map (Rat.cast : ℚ → ℝ) *ᵥ x = x
          rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec])
      z k a hz0Impl hzkImpl (by rw [Matrix.one_mul]; exact hza)

end PureShimura.SpecialPointFrobenius
