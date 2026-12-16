import P.NumberFieldAbc.NumberFieldGaussianGeometry.NumberFieldBasisFinrankActData
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix

noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module

private def matrixInProof_255 {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (ι : Type)
    [DecidableEq ι] :
    Matrix ι (ι × n) 𝔽 :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

private theorem algebraMapEqMatrix {𝔽 n ι κ : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n]
    [DecidableEq n]
    (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℚ) :
    funcGtCardIdentity b (t.map (algebraMap ℚ 𝔽)) = Matrix.blockDiagonal fun _ : n => t :=
  BasisTensorProductTheory.matrixIdentity_234 b t

private theorem submoduleSystemIdentity_50 {M : FiniteMassSubmoduleSystem.{0} ℚ} {ι κ J : Type} [Fintype ι] [Fintype κ]
    [Fintype J] [DecidableEq J]
    (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (SubmoduleSystem.Sub.pi fun _ : J => B).comap (Matrix.blockDiagonal fun _ : J => t) = SubmoduleSystem.Sub.pi fun _ : J =>
        B.comap t :=
  SubmoduleSystem.Sub.ext fun x => by simp only [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.submoduleSystemIff, BasisTensorProductTheory.arithmeticActionIdentity_46]

namespace NumberFieldBasisFinrankActData
variable {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGaussianGeometry 𝔽 ω)

private theorem cardPos : (0 : ℝ) < Fintype.card (Fin (finrank ℚ 𝔽)) := by
  rw [Fintype.card_fin]; exact_mod_cast Module.finrank_pos

private theorem iffOrderHomClassMono {ι : Type} [Fintype ι] {S T : E.B.M.Sub ι} : E.st.e ι S ≤ E.st.e ι T ↔
    S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (E.st.e ι) h⟩
  have h1 : E.st.e ι (S ⊓ T) = E.st.e ι S := by rw [map_inf, inf_eq_left.2 h]
  have h2 : FiniteMassSubmoduleSystem.rank (S ⊓ T) = FiniteMassSubmoduleSystem.rank S := by
    have h3 := congrArg FiniteMassSubmoduleSystem.rank h1
    rw [E.st.logLeNatAbs, E.st.logLeNatAbs] at h3
    exact mul_left_cancel₀ cardPos.ne' h3
  exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun hlt => (FiniteMassSubmoduleSystem.strictMono_rank hlt).ne h2)

private theorem injectiveInProof_7 {ι : Type} [Fintype ι] : Function.Injective (E.st.e ι) := fun _ _ h =>
  le_antisymm (E.iffOrderHomClassMono.1 h.le) (E.iffOrderHomClassMono.1 h.ge)

private theorem botIdentity_17 {ι : Type} [Fintype ι] : E.ext ι ⊥ = ⊥ :=
  E.injectiveInProof_7 (by rw [map_bot (E.st.e ι), E.zEqW]; exact SubmoduleSystem.Sub.subEqBot_10)

private theorem algebraMapIdentity_42 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊓ V) =
    E.ext ι U ⊓ E.ext ι V :=
  E.injectiveInProof_7 (by rw [map_inf (E.st.e ι), E.zEqW, E.zEqW, E.zEqW]; exact SubmoduleSystem.Sub.subIdentity_8
                                 (fun _ => U) fun _ => V)

private theorem injectiveMapSupEq {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊔ V) =
    E.ext ι U ⊔ E.ext ι V :=
  E.injectiveInProof_7 (by rw [map_sup (E.st.e ι), E.zEqW, E.zEqW, E.zEqW]; exact SubmoduleSystem.Sub.subIdentity_10
                                 (fun _ => U) fun _ => V)

private theorem evalIdentityIdentity_2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub ι) :
    E.ext κ (U.map t) = (E.ext ι U).map (t.map (algebraMap ℚ 𝔽)) :=
  E.injectiveInProof_7 (by rw [E.st.map, E.zEqW, E.zEqW, algebraMapEqMatrix, BasisTensorProductTheory.subIdentity_30])

private theorem comapSubmoduleIdentity_51 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub κ) :
    E.ext ι (U.comap t) = (E.ext κ U).comap (t.map (algebraMap ℚ 𝔽)) :=
  E.injectiveInProof_7 (by rw [E.st.comap, E.zEqW, E.zEqW, algebraMapEqMatrix, submoduleSystemIdentity_50])

private theorem keySumConstEq {ι : Type} [Fintype ι] (U : A.M.Sub ι) : FiniteMassSubmoduleSystem.rank (E.ext ι U) =
    FiniteMassSubmoduleSystem.rank U := by
  have h := E.st.logLeNatAbs (E.ext ι U)
  rw [E.zEqW, FiniteMassSubmoduleSystem.submoduleSystemEqSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ cardPos.ne' h).symm

private theorem reprEq {ι : Type} [Fintype ι] (U V : A.M.Sub ι) :
    RealValuedLattice.rankDistance (E.ext ι U) (E.ext ι V) = RealValuedLattice.rankDistance U V := by
  rw [RealValuedLattice.rankDistance, RealValuedLattice.rankDistance, ← E.injectiveMapSupEq, ← E.algebraMapIdentity_42, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq,
      FiniteMassSubmoduleSystem.subCardEq,
    FiniteMassSubmoduleSystem.subCardEq, E.keySumConstEq, E.keySumConstEq]

private theorem matrixLeS_2 {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝔽) (S : E.B.M.Sub ι) :
    S.map (c • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [actIdentity, arithmeticActionEqEval]
  exact S.1.smul_mem c hx

private theorem reprIdentity_26 {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
    (j k : n) :
    ∑ m, b.repr 1 m * b.repr (b j * b m) k = if j = k then 1 else 0 := by
  have h : ∑ m, b.repr 1 m • (b j * b m) = b j := by
    simp_rw [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, mul_one]
  have h2 := congrArg (fun y => b.repr y k) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul,
    b.repr_self, Finsupp.single_apply] at h2
  exact h2

private theorem matrixEqS_3 {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) :
    (E.ext _ (E.st.e ι S)).map (matrixInProof_255 E.b ι) = S := by
  refine E.injectiveInProof_7 ?_
  rw [E.st.map, E.zEqW]
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, hvImpl, rfl⟩
    have key : ArithmeticProofFramework.arithmeticAction A.M.W (funcGtCardIdentity E.b (matrixInProof_255 E.b ι)) v =
        ∑ m, ArithmeticProofFramework.arithmeticAction A.M.W (funcGtCardIdentity E.b (E.b m • (1 : Matrix ι ι 𝔽))) fun p => v (p, m) := by
      funext ⟨i, k⟩
      simp only [arithmeticActionEqSum, Finset.sum_apply, funcGtCardIdentity, matrixInProof_255, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, map_zero,
          Finsupp.coe_zero, Pi.zero_apply,
        zero_smul, apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel,
            Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    rw [key]
    refine (E.st.e ι S).1.sum_mem fun m _ => ?_
    have hle : (E.st.e ι S).map (funcGtCardIdentity E.b (E.b m • (1 : Matrix ι ι 𝔽))) ≤ E.st.e ι S := by
      rw [← E.st.map]; exact OrderHomClass.mono _ (E.matrixLeS_2 _ S)
    exact hle ⟨_, SubmoduleSystem.Sub.submoduleSystemIff.1 hvImpl m, rfl⟩
  · refine ⟨fun q => E.b.repr 1 q.2 • x q.1, SubmoduleSystem.Sub.submoduleSystemIff.2 fun m =>
        (E.st.e ι S).1.smul_mem (E.b.repr 1 m) hx, ?_⟩
    funext ⟨i, k⟩
    simp only [arithmeticActionEqSum, funcGtCardIdentity, matrixInProof_255, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul,
        Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul]
    simp only [mul_comm _ (E.b.repr 1 _), reprIdentity_26, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

private theorem submoduleSystemFinrank {ι : Type} [Fintype ι] {S : E.B.M.Sub ι} (h : SubmoduleSystem.GeneratedBy E.B.stepSubspaces ι S) :
    SubmoduleSystem.GeneratedBy A.stepSubspaces (ι × Fin (finrank ℚ 𝔽)) (E.st.e ι S) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [E.step, E.zEqW]
    exact SubmoduleSystem.GeneratedBy.productSubmodules fun _ => SubmoduleSystem.GeneratedBy.gen ⟨x, a, hx, rfl⟩
  | bot => rw [map_bot]; exact SubmoduleSystem.GeneratedBy.bot _
  | inf _ _ a b => rw [map_inf]; exact a.inf b
  | sup _ _ a b => rw [map_sup]; exact a.sup b
  | map t _ a => rw [E.st.map]; exact a.map _
  | comap t _ a => rw [E.st.comap]; exact a.comap _

private theorem submoduleSystem_3 {ι : Type} [Fintype ι] {U : A.M.Sub ι} (h : SubmoduleSystem.GeneratedBy A.stepSubspaces ι U) :
    SubmoduleSystem.GeneratedBy E.B.stepSubspaces ι (E.ext ι U) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← E.step]
    exact SubmoduleSystem.GeneratedBy.gen ⟨x, a, hx, rfl⟩
  | bot => rw [E.botIdentity_17]; exact SubmoduleSystem.GeneratedBy.bot _
  | inf _ _ a b => rw [E.algebraMapIdentity_42]; exact a.inf b
  | sup _ _ a b => rw [E.injectiveMapSupEq]; exact a.sup b
  | map t _ a => rw [E.evalIdentityIdentity_2]; exact a.map _
  | comap t _ a => rw [E.comapSubmoduleIdentity_51]; exact a.comap _

private theorem submoduleSystemStrictBound {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ S', SubmoduleSystem.GeneratedBy E.B.stepSubspaces ι S' ∧ RealValuedLattice.rankDistance S S' < ε := by
  classical
  obtain ⟨Y, hY, hd⟩ := A.dense _ (E.st.e ι S) ε hε
  refine ⟨(E.ext _ Y).map (matrixInProof_255 E.b ι), (E.submoduleSystem_3 hY).map _, ?_⟩
  calc RealValuedLattice.rankDistance S ((E.ext _ Y).map (matrixInProof_255 E.b ι))
      = RealValuedLattice.rankDistance ((E.ext _ (E.st.e ι S)).map (matrixInProof_255 E.b ι))
          ((E.ext _ Y).map (matrixInProof_255 E.b ι)) := by
        rw [E.matrixEqS_3]
    _ ≤ RealValuedLattice.rankDistance (E.ext _ (E.st.e ι S)) (E.ext _ Y) := FiniteMassSubmoduleSystem.subBound_7 _ _ _
    _ = RealValuedLattice.rankDistance (E.st.e ι S) Y := E.reprEq _ _
    _ < ε := hd

end NumberFieldBasisFinrankActData

theorem submoduleSystem_10 : SubConditionCondition := fun _ _ _ _ _ E =>
  ⟨fun _ _ _ h => E.submoduleSystemFinrank h, fun _ _ _ h => E.submoduleSystem_3 h, fun _ _ S ε hε =>
      E.submoduleSystemStrictBound S ε hε⟩

end Arithmetic.AllDegreesForm

end

namespace Arithmetic.AllDegreesForm
open NumberField Module NumberField.mixedEmbedding modularFormCard
open scoped nonZeroDivisors

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma minkowskiBoundEqENNReal (I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ) :
    minkowskiBound 𝔽 I = ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽)) *
      minkowskiBound 𝔽 1 := by
  rw [minkowskiBound, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp only [Units.val_one, map_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, mul_assoc]

private noncomputable def minkowskiBoundToReal (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : ℝ :=
  (minkowskiBound 𝔽 1).toReal + 1

private lemma oneBound_144 : 1 ≤ minkowskiBoundToReal 𝔽 := by
  unfold minkowskiBoundToReal
  linarith [ENNReal.toReal_nonneg (a := minkowskiBound 𝔽 1)]

private lemma normBoundInProof_11 {x : 𝓞 𝔽} (hx : x ≠ 0) :
    (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := (Algebra.norm_ne_zero_iff).2 hx
  have : (1 : ℤ) ≤ |Algebra.norm ℤ x| := Int.one_le_abs h
  exact_mod_cast this

private lemma yNeHouse {x : 𝓞 𝔽} (hx : x ≠ 0) :
    ∃ y : 𝓞 𝔽, y ≠ 0 ∧ x ∣ y ∧
      house (y : 𝔽) ≤ (minkowskiBoundToReal 𝔽 * |((Algebra.norm ℤ x : ℤ) : ℝ)|) ^ ((finrank ℚ 𝔽 :
          ℝ)⁻¹) := by
  classical
  set N : ℝ := |((Algebra.norm ℤ x : ℤ) : ℝ)| with hXIdentity_2
  have hN : 1 ≤ N := normBoundInProof_11 hx
  set M := minkowskiBoundToReal 𝔽
  have hM : 1 ≤ M := oneBound_144
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  set t : ℝ := (M * N) ^ ((finrank ℚ 𝔽 : ℝ)⁻¹) with htdef
  have ht0Impl : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have htd : t ^ finrank ℚ 𝔽 = M * N := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne',
        Real.rpow_one]
  have hx' : ((x : 𝔽)) ≠ 0 := by exact_mod_cast hx
  let I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton _ (x : 𝔽))
        (by rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hx')
  have habs : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽) : ℚ) : ℝ) = N := by
    rw [Units.val_mk0, FractionalIdeal.absNorm_span_singleton, ← Algebra.coe_norm_int, hXIdentity_2]
    push_cast
    rfl
  have hvol : minkowskiBound 𝔽 I < MeasureTheory.volume (convexBodyLT 𝔽 fun _ => t.toNNReal) := by
    rw [minkowskiBoundEqENNReal, convexBodyLT_volume, habs, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.toNNReal_pow ht0Impl, htd]
    have hB : minkowskiBound 𝔽 1 ≠ ⊤ := (minkowskiBound_lt_top 𝔽 1).ne
    calc ENNReal.ofReal N * minkowskiBound 𝔽 1 =
          ENNReal.ofReal (N * (minkowskiBound 𝔽 1).toReal) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB]
      _ < ENNReal.ofReal (M * N) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          have : M = (minkowskiBound 𝔽 1).toReal + 1 := rfl
          rw [this]
          nlinarith
      _ = 1 * ((M * N).toNNReal : ENNReal) := by rw [one_mul]; rfl
      _ ≤ (convexBodyLTFactor 𝔽 : ENNReal) * ((M * N).toNNReal : ENNReal) := by
          gcongr
          exact_mod_cast one_le_convexBodyLTFactor 𝔽
  obtain ⟨y, hyI, hy0, hyw⟩ := exists_ne_zero_mem_ideal_lt 𝔽 I hvol
  rw [Units.val_mk0, FractionalIdeal.mem_spanSingleton] at hyI
  obtain ⟨z, rfl⟩ := hyI
  have hzx : ((z * x : 𝓞 𝔽) : 𝔽) = z • (x : 𝔽) := by
    rw [Algebra.smul_def]; rfl
  refine ⟨z * x, ?_, dvd_mul_left x z, ?_⟩
  · intro h
    apply hy0
    rw [← hzx, h]
    rfl
  · rw [hzx, house, canonicalEmbedding.norm_le_iff]
    intro φ
    have := hyw (InfinitePlace.mk φ)
    rw [InfinitePlace.apply, Real.coe_toNNReal _ ht0Impl] at this
    exact this.le

private lemma powEqMul_28 (χ : 𝓞 𝔽 → ℝ) (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    {a : 𝓞 𝔽} (ha : a ≠ 0) : ∀ k : ℕ, χ (a ^ k) = k * χ a
  | 0 => by
      have h := hmul 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      linarith
  | k + 1 => by
      rw [pow_succ, hmul _ _ (pow_ne_zero k ha) ha, powEqMul_28 χ hmul ha k]
      push_cast
      ring

private lemma logIdentity_20 {q : ℤ} (hq : (1 : ℝ) ≤ |(q : ℝ)|) : intLogHeight q = Real.log |(q : ℝ)| := by
  rw [intLogHeight, max_eq_right hq]

private lemma normFinrankBound (χ : 𝓞 𝔽 → ℝ) (c C : ℝ) (hc : 0 ≤ c)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    (hbdImpl : ∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * varLocalHeight a + C) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    χ a ≤ c * normFinrank a := by
  set d : ℝ := (finrank ℚ 𝔽 : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  set N : ℝ := |((Algebra.norm ℤ a : ℤ) : ℝ)|
  have hN : 1 ≤ N := normBoundInProof_11 ha
  set M := minkowskiBoundToReal 𝔽
  have hM : 1 ≤ M := oneBound_144
  have differentiableOnEqExp : normFinrank a = Real.log N / d := by
    rw [normFinrank, logIdentity_20 hN]
  set K : ℝ := c * Real.log M / d + C
  have key : ∀ k : ℕ, (k : ℝ) * (χ a - c * (Real.log N / d)) ≤ K := by
    intro k
    obtain ⟨y, hy0, ⟨z, hz⟩, hy⟩ := yNeHouse (pow_ne_zero k ha)
    have hz0Impl : z ≠ 0 := by rintro rfl; exact hy0 (by rw [hz, mul_zero])
    have h1 : (k : ℝ) * χ a ≤ χ y := by
      rw [hz, hmul _ _ (pow_ne_zero k ha) hz0Impl, powEqMul_28 χ hmul ha k]
      linarith [(hbdImpl z hz0Impl).1]
    have integerInProof_15 : |((Algebra.norm ℤ (a ^ k) : ℤ) : ℝ)| = N ^ k := by
      rw [map_pow]; push_cast; rw [abs_pow]
    rw [integerInProof_15] at hy
    have hMN : 0 < M * N ^ k := by positivity
    have honeImpl : 1 ≤ (M * N ^ k) ^ d⁻¹ :=
      Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hN)) (inv_nonneg.2 hd.le)
    have h2 : varLocalHeight y ≤ (Real.log M + k * Real.log N) / d := by
      rw [varLocalHeight]
      calc Real.log (max 1 (house (y : 𝔽))) ≤ Real.log ((M * N ^ k) ^ d⁻¹) :=
            Real.log_le_log (by positivity) (max_le honeImpl hy)
        _ = (Real.log M + k * Real.log N) / d := by
            rw [Real.log_rpow hMN, Real.log_mul (by positivity) (by positivity), Real.log_pow]
            field_simp
    have h3 := (hbdImpl y hy0).2
    have h4 : c * varLocalHeight y ≤ c * ((Real.log M + k * Real.log N) / d) := mul_le_mul_of_nonneg_left h2 hc
    have : c * ((Real.log M + k * Real.log N) / d) =
        c * Real.log M / d + k * (c * (Real.log N / d)) := by
      field_simp
    nlinarith
  rw [differentiableOnEqExp]
  by_contra hlt
  push Not at hlt
  set ε := χ a - c * (Real.log N / d)
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (K / ε)
  have := key k
  rw [div_lt_iff₀ hε] at hk
  linarith

theorem normNormNeZeroIff : NumberFieldNormFinrankCondition_2 := by
  intro 𝔽 _ _ χ c C hc hmul hbdImpl hint a ha
  set n : ℤ := Algebra.norm ℤ a with hn
  have hn0Impl : n ≠ 0 := (Algebra.norm_ne_zero_iff).2 ha
  have hN : (1 : ℝ) ≤ |(n : ℝ)| := normBoundInProof_11 ha
  set d : ℕ := finrank ℚ 𝔽 with hd
  have hDPos : 0 < d := Module.finrank_pos
  obtain ⟨b, hb⟩ : a ∣ (n : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hb0Impl : b ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hb
    exact hn0Impl hb
  have hnb : Algebra.norm ℤ b = n ^ (d - 1) := by
    have h := congrArg (Algebra.norm ℤ) hb
    rw [map_mul, ← hn, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
        RingOfIntegers.rank] at h
    have hd' : d = (d - 1) + 1 := (Nat.succ_pred_eq_of_pos hDPos).symm
    rw [← hd, hd', pow_succ'] at h
    exact (mul_left_cancel₀ hn0Impl h).symm
  have hsum : χ a + χ b = c * Real.log |(n : ℝ)| := by
    rw [← hmul a b ha hb0Impl, ← hb, hint n hn0Impl, logIdentity_20 hN]
  have hMinkowskiBound := normFinrankBound χ c C hc hmul hbdImpl hb0Impl
  have hLeRflIdentity_11 := normFinrankBound χ c C hc hmul hbdImpl ha
  have hlb : normFinrank b = (((d - 1 : ℕ) : ℝ) * Real.log |(n : ℝ)|) / d := by
    rw [normFinrank, hnb, logIdentity_20 (by push_cast; rw [abs_pow]; exact one_le_pow₀ hN)]
    push_cast
    rw [abs_pow, Real.log_pow]
  have hla : normFinrank a = Real.log |(n : ℝ)| / d := by
    rw [normFinrank, ← hn, logIdentity_20 hN]
  rw [hlb] at hMinkowskiBound
  rw [hla] at hLeRflIdentity_11 ⊢
  have hdR : (0 : ℝ) < d := by exact_mod_cast hDPos
  have hcast : (((d - 1 : ℕ) : ℝ)) = d - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hMinkowskiBound
  have e1 : c * ((((d : ℝ) - 1) * Real.log |(n : ℝ)|) / d) =
      c * Real.log |(n : ℝ)| - c * (Real.log |(n : ℝ)| / d) := by
    field_simp
  apply le_antisymm hLeRflIdentity_11
  linarith

end Arithmetic.AllDegreesForm
