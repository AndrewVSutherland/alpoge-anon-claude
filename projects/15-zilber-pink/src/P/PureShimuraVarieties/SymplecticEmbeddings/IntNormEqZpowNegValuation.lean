import P.PureShimuraVarieties.SymplecticEmbeddings.Rules

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings.CastNeOneIsOpenSphereTheory
open Matrix BinaryPolynomialImpl Topology
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2)

theorem mapDomainEqDegree {R : Type} [Monoid R] {φ ψ a b c : R} (h : φ * a = b * φ) (k : ψ * b = c * ψ) : ψ * φ * a = c * (ψ * φ) := by
  rw [mul_assoc, h, ← mul_assoc, k, mul_assoc]
theorem tiImpl {R : Type} [Monoid R] {χ : Rˣ} {a b : R} (h : χ.1 * a = b * χ.1) : χ⁻¹.1 * b = a * χ⁻¹.1 := by
  rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, h, Units.mul_inv_cancel_right]
variable {D : Dt} {g : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : Pt g} {i : matrixSymplecticGroup g ℚ} {c₁ c₂ c₃ : numberFieldHeight y U ρ i}
section
variable {K : Type} [Field K] [CharZero K] {φ ψ : matrixSymplecticGroup g K}
theorem subalgebraInProof_127 : subalgebraInProof_22 c₁ c₁ (1 : matrixSymplecticGroup g K) := ⟨fun _ _ => by rw [one_mul, mul_one], fun _ _ => by rw [one_mul, mul_one]⟩
theorem subalgebraInProof_34 (h : subalgebraInProof_22 c₁ c₂ φ) (k : subalgebraInProof_22 c₂ c₃ ψ) : subalgebraInProof_22 c₁ c₃ (ψ * φ) :=
  ⟨fun x m => mapDomainEqDegree (h.1 x m) (k.1 x m), fun b m => mapDomainEqDegree (h.2 b m) (k.2 b m)⟩
theorem subalgebraInProof_49 {χ : (matrixSymplecticGroup g K)ˣ} (h : subalgebraInProof_22 c₁ c₂ χ.1) : subalgebraInProof_22 c₂ c₁ χ⁻¹.1 := ⟨fun x m => tiImpl (h.1 x m), fun b m => tiImpl (h.2 b m)⟩
theorem subalgebraMatrix_8 {φ : matrixSymplecticGroup g ℚ} (h : subalgebraInProof_22 c₁ c₂ φ) : subalgebraInProof_22 c₁ c₂ (matrixInProof_10 K φ) :=
  ⟨fun x m => (map_mul _ _ _).symm.trans ((congrArg (matrixInProof_10 K) (h.1 x m)).trans (map_mul _ _ _)),
    fun x m => (map_mul _ _ _).symm.trans ((congrArg (matrixInProof_10 K) (h.2 x m)).trans (map_mul _ _ _))⟩
theorem subalgebraInProof_223 (h : subalgebraInProof_22 c₁ c₂ φ) (f : K →ₗ[ℚ] ℚ) : subalgebraInProof_22 c₁ c₂ (φ.map f) :=
  ⟨fun x m => (algebraMapEqMul_3 f _ φ).symm.trans ((congrArg (·.map f) (h.1 x m)).trans (algebraMapEqMul_2 f _ φ)),
    fun x m => (algebraMapEqMul_3 f _ φ).symm.trans ((congrArg (·.map f) (h.2 x m)).trans (algebraMapEqMul_2 f _ φ))⟩
theorem matrixIdentity_1114 (h : subalgebraInProof_22 c₁ c₂ φ) {x} (m : x ∈ submoduleInProof_103 U K) : φ * matrixInProof_30 c₁.ρ' K x = matrixInProof_30 c₂.ρ' K x * φ := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨x, m, rfl⟩ := m; rw [matrixEqCast, matrixEqCast]; exact h.1 x m
  | zero => simp
  | add _ _ _ _ a b => rw [map_add, map_add, mul_add, add_mul, a, b]
  | smul c _ _ a => rw [map_smul, map_smul, mul_smul_comm, smul_mul_assoc, a]
theorem continuousLinearMapProj {T φ : matrixSymplecticGroup g ℚ} (h : SubalgebraEndMatrixCondition c₁ c₂ T φ) (k : subalgebraInProof_22 c₂ c₁ ψ) : (ψ * matrixInProof_10 K φ).trace = (ψ * matrixInProof_10 K T).trace := mEqN fun f => by
  have t : ∀ M : matrixSymplecticGroup g K, f M.trace = (M.map f).trace := fun M => map_sum f _ _
  rw [t, t, algebraMapEqMul_3, algebraMapEqMul_3, h.2 _ (subalgebraInProof_223 k f)]
theorem mulMembership_5 {x} (m : x ∈ submoduleInProof_103 U K) : matrixInProof_30 ρ K x ∈ bAImpl K (subalgebraInProof_20 U ρ i) :=
  (Submodule.span_le (p := (bAImpl K (subalgebraInProof_20 U ρ i)).toSubmodule.comap (matrixInProof_30 ρ K))).2 (by
    rintro _ ⟨x, m, rfl⟩
    exact Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩), (matrixEqCast ρ K x).symm⟩) m
theorem matrixMemSubalgebraMatrix {A : Subalgebra ℚ (matrixSymplecticGroup g ℚ)} {a} (h : a ∈ subalgebraMatrix A) : matrixInProof_10 K a ∈ subalgebraMatrix (bAImpl K A) := ⟨Algebra.subset_adjoin ⟨a, h.1, rfl⟩,
  fun _ m => mulIdentity_34 m (by rintro _ ⟨b, m, rfl⟩; rw [← map_mul, h.2 b m, map_mul])⟩
theorem subalgebraMatrixMembership {A : Subalgebra ℚ (matrixSymplecticGroup g ℚ)} (h : φ ∈ subalgebraMatrix (bAImpl K A)) (f : K →ₗ[ℚ] ℚ) : φ.map f ∈ subalgebraMatrix A :=
  ⟨iffSubmoduleSpan.1 ((toSubmoduleEqSubmodule_2 A).le h.1) f, fun a m => by rw [← algebraMapEqMul_2, h.2 _ (Algebra.subset_adjoin ⟨a, m, rfl⟩), algebraMapEqMul_3]⟩
end
variable {l m : ℕ} [Fact l.Prime] {n n' χ : matrixSymplecticGroup g ℚ_[l]}
variable (c₁ c₂ n) in
def PullBindCondition : Prop := (∀ b ∈ rulesImpl U ρ i, n * matrixInProof_10 _ b = matrixInProof_10 _ b * n) ∧
  ∀ x ∈ submoduleInProof_103 U ℚ_[l], n * matrixInProof_30 ρ _ ((c₁.w l)⁻¹.1 *ᵥ x) = matrixInProof_30 ρ _ ((c₂.w l)⁻¹.1 *ᵥ x) * n
theorem valuationLtOne_9 (c : numberFieldHeight y U ρ i) {x} (h : x ∈ submoduleInProof_103 U ℚ_[l]) : (c.V l).1 * matrixInProof_30 ρ _ ((c.w l)⁻¹.1 *ᵥ x) = matrixInProof_30 c.ρ' _ x * (c.V l).1 := by
  rw [(c.valuationLtOne_9 l _ (c.valuationLtOne_9 l x h).1.2).2, mulVec_mulVec, Units.mul_inv, one_mulVec]
theorem totalDegreeIffEval (h : subalgebraInProof_22 c₁ c₂ χ) : PullBindCondition c₁ c₂ ((c₂.V l)⁻¹.1 * (χ * (c₁.V l).1)) :=
  ⟨fun b m => mapDomainEqDegree (mapDomainEqDegree (c₁.vb l b m) (h.2 b m)) (tiImpl (c₂.vb l b m)), fun _ m => mapDomainEqDegree (mapDomainEqDegree (valuationLtOne_9 c₁ m) (matrixIdentity_1114 h m)) (tiImpl (valuationLtOne_9 c₂ m))⟩
theorem up (h : PullBindCondition c₁ c₂ n) : subalgebraInProof_22 c₁ c₂ ((c₂.V l).1 * (n * (c₁.V l)⁻¹.1)) := ⟨fun x m => by
  have m' : (fun j => (x j : ℚ_[l])) ∈ submoduleInProof_103 U ℚ_[l] := Submodule.subset_span ⟨x, m, rfl⟩
  have := mapDomainEqDegree (mapDomainEqDegree (tiImpl (valuationLtOne_9 c₁ m')) (h.2 _ m')) (valuationLtOne_9 c₂ m')
  rwa [matrixEqCast, matrixEqCast] at this, fun b m => mapDomainEqDegree (mapDomainEqDegree (tiImpl (c₁.vb l b m)) (h.1 b m)) (c₂.vb l b m)⟩
theorem PullBindCondition.matrixInProof_30 (h : PullBindCondition c₁ c₂ n) {x} (m : x ∈ submoduleInProof_103 U ℚ_[l]) : n * matrixInProof_30 ρ _ x = matrixInProof_30 ρ _ ((c₂.w l)⁻¹.1 *ᵥ (c₁.w l).1 *ᵥ x) * n := by
  rw [← h.2 _ (c₁.valuationLtOne_9 l x m).1.1, mulVec_mulVec, Units.inv_mul, one_mulVec]
variable (u : subfieldInProof_2 y U ρ τ i) (z : subringInProof_27 U ρ τ i) (m0 : 0 < m)
include u
theorem iMemRules : i ∈ rulesImpl U ρ i := by
  rintro _ (rfl | ⟨x, m, rfl⟩)
  exacts [rfl, (u.im.2.2 x m).symm]
theorem valuationLtIsAlgebraic (h : PullBindCondition c₁ c₂ n) (e : n * n' = 1) : ∀ a ∈ subgroupInProof_8 U ρ i m l, n * a * n' ∈ subgroupInProof_8 U ρ i m l := by
  rintro _ (rfl | ⟨x, ⟨a, b⟩, rfl⟩)
  · exact .inl (by rw [h.1 i (iMemRules u), mul_assoc, e, mul_one])
  exact .inr ⟨_, ⟨(c₂.valuationLtOne_9 l _ (c₁.valuationLtOne_9 l x a).1.1).1.2, sumMemMulMemMem (c₂.int l).2.2 (sumMemMulMemMem (c₁.int l).2.1 b)⟩, by
    simp only [mul_smul_comm, smul_mul_assoc, h.matrixInProof_30 a, mul_assoc, e, mul_one]⟩
include z m0
omit u in
theorem zModIff (h : PullBindCondition c₁ c₂ n) : n ∈ Algebra.adjoin ℚ_[l] (subgroupInProof_8 U ρ i m l) := let ⟨_, _, d⟩ := z.dA
  (z.valuationLtIsAlgebraic m l m0).ge (d.wMembership_10 fun b c => h.1 b fun a k => c a (Algebra.subset_adjoin k))
theorem dNotMemAdjoin {χ : (matrixSymplecticGroup g ℚ_[l])ˣ} (h : subalgebraInProof_22 c₁ c₂ χ.1) : matrixInProof_2 (subgroupInProof_8 U ρ i m l) ((c₂.V l)⁻¹ * (χ * c₁.V l)).1 ((c₁.V l)⁻¹ * (χ⁻¹ * c₂.V l)).1 :=
  have e : ((c₂.V l)⁻¹ * (χ * c₁.V l)).1 * ((c₁.V l)⁻¹ * (χ⁻¹ * c₂.V l)).1 = 1 := by
    rw [← Units.val_mul, Units.val_eq_one]; group
  ⟨zModIff z m0 (totalDegreeIffEval h), zModIff z m0 (totalDegreeIffEval (subalgebraInProof_49 h)), e, fun a k => ⟨valuationLtIsAlgebraic u (totalDegreeIffEval h) e a k, valuationLtIsAlgebraic u (totalDegreeIffEval (subalgebraInProof_49 h)) (mul_eq_one_comm.1 e) a k⟩⟩
theorem subalgebraMatrixIff : n ∈ subalgebraMatrix (Algebra.adjoin ℚ_[l] (subgroupInProof_8 U ρ i m l)) ↔ PullBindCondition c₁ c₁ n := by
  refine ⟨fun h => ?_, fun h => ⟨zModIff z m0 h, fun a k => mulIdentity_34 k ?_⟩⟩
  · rw [z.valuationLtIsAlgebraic m l m0] at h
    exact ⟨fun b k => mulIdentity_34 h.1 (by rintro _ ⟨a, m, rfl⟩; rw [← map_mul, mulIdentity_34 m k, map_mul]),
      fun x k => (h.2 _ (mulMembership_5 (c₁.valuationLtOne_9 l x k).1.2)).symm⟩
  rintro _ (rfl | ⟨x, ⟨a, -⟩, rfl⟩)
  · exact (h.1 i (iMemRules u)).symm
  rw [mul_smul_comm, smul_mul_assoc, h.matrixInProof_30 a, mulVec_mulVec, Units.inv_mul, one_mulVec]

omit u z m0 in
theorem equivPerm_5 (algebraMapEqSingle : SubfieldSubringCondition_2) (existsMvPolynomialTotalDegree : IsIntegralComapCondition) (mvPolynomialIffValuation : ValuationSubringComapCondition) : MvPolynomialBallCondition := fun D g => ⟨Fintype.card (Fin (Fintype.card (idealMvPowerSeries_2 g)) → Fin (Fintype.card (idealMvPowerSeries_2 g) + 1)) +
    Fintype.card (idealMvPowerSeries_2 g), fun y U ρ τ i m M G l _ valueEqZero_22 => by
  have u := G.un
  have z := (algebraMapEqSingle D g).choose_spec y U ρ τ i u
  have e := z.valuationLtIsAlgebraic m l G.pos
  obtain ⟨Λ, _, ε, I⟩ := existsMatrix_9 (Algebra.adjoin ℚ_[l] (subgroupInProof_8 U ρ i m l))
  have L : subInProof_13 (subgroupInProof_8 U ρ i m l) ε := ⟨I, let ⟨_, _, d⟩ := z.dA; e ▸ ⟨_, _, d.toAffinePoint⟩, 0, fun o k =>
    mvPolynomialIdentity_87.2 ((Submonoid.closure_le (S := (subringMatrix_5 l).toSubmonoid)).2 (G.int l) k)⟩
  refine ⟨?_, fun r addBound_2 c₁ c₂ T φ ⟨χ, a, b, b'⟩ mvPolynomialInProof_7 pr => ?_⟩
  · obtain ⟨f, hf⟩ := L.idealInclusion
    let S : Setoid (numberFieldHeight y U ρ i) := ⟨fun c c' => ∃ χ : (matrixSymplecticGroup g ℚ_[l])ˣ, subalgebraInProof_22 c c' χ.1, fun _ => ⟨1, subalgebraInProof_127⟩, fun ⟨_, h⟩ => ⟨_, subalgebraInProof_49 h⟩,
      fun ⟨a, h⟩ ⟨b, k⟩ => ⟨b * a, subalgebraInProof_34 h k⟩⟩
    choose χ hχ using fun c => Quotient.mk_out (s := S) c
    refine ⟨fun c => (Fintype.equivFin _ (f ((c.V l)⁻¹ * (χ c * (Quotient.mk S c).out.V l)).1)).castAdd _, fun c₁ c₂ h ⟨φ, k⟩ => ?_⟩
    have h₁ := hχ c₁
    replace h := (Fintype.equivFin _).injective (Fin.castAdd_injective _ _ h)
    rw [Quotient.sound (s := S) ⟨Units.map (matrixInProof_10 ℚ_[l]).toMonoidHom φ, subalgebraMatrix_8 k⟩] at h₁ h
    obtain ⟨a, measureInProof_2, k', e₁, k₁, k₂⟩ := hf _ _ _ _ (dNotMemAdjoin u z G.pos (hχ c₂)) (dNotMemAdjoin u z G.pos h₁) h.symm
    refine ⟨c₂.V l * (⟨_, k', e₁, mul_eq_one_comm.1 e₁⟩ * (c₁.V l)⁻¹), ?_, mul_mem (c₂.int l).1.1 (mul_mem (G.supportLeLog l valueEqZero_22 k₁) (c₁.int l).1.2),
      mul_mem (mul_mem (c₁.int l).1.1 (G.supportLeLog l valueEqZero_22 k₂)) (c₂.int l).1.2⟩
    convert subalgebraInProof_34 (subalgebraInProof_34 (subalgebraInProof_49 h₁) (hχ c₂)) (up ((subalgebraMatrixIff (c₁ := c₂) u z G.pos).1 measureInProof_2)) using 1
    simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  have valuationBound := (subalgebraMatrixIff u z G.pos).2 (totalDegreeIffEval (subalgebraInProof_34 (subalgebraMatrix_8 pr.1) (subalgebraInProof_49 a)))
  obtain ⟨s, t, e₂, h⟩ : ∃ s t : ℕ, r = l ^ s * t ∧ (s = 1 ∨ ¬ l ∣ r) := (em (l ∣ r)).elim (fun ⟨t, e⟩ => ⟨1, t, by rw [e, pow_one], .inl rfl⟩)
    fun h => ⟨0, r, by rw [pow_zero, one_mul], .inr h⟩
  have := L.evalIdentity_3 (G.supportLeLog l valueEqZero_22) valuationBound (fun v mv lieLeNorm => by
    have := continuousLinearMapProj pr (subalgebraInProof_34 (subalgebraInProof_49 a) (up ((subalgebraMatrixIff (c₁ := c₁) u z G.pos).1 mv)))
    rw [← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, this]
    exact sum_mem fun j _ => mul_mem (mul_mem (mul_mem (c₁.int l).1.1 (mul_mem lieLeNorm (c₁.int l).1.2)) b') (mvPolynomialInProof_7.zModIff _) j j) s (h.imp_right fun h j n => by
    generalize (c₁.V l)⁻¹.1 * _ = x at valuationBound n ⊢
    obtain ⟨P⟩ := (mvPolynomialIffValuation l).1
    have c : Continuous fun x : matrixSymplecticGroup g ℚ_[l] => (x * ε j + (1 - ε j)).det := Continuous.matrix_det (by fun_prop)
    obtain ⟨f, k⟩ := matrixMemO (Padic.denseRange_ratCast l) x ((IsUltrametricDist.isOpen_sphere (0 : ℚ_[l]) (norm_ne_zero_iff.2 n)).preimage c
      |>.mem_nhds (mem_sphere_zero_iff_norm.2 rfl))
    replace k := mem_sphere_zero_iff_norm.1 k
    have m₀ := subalgebraMatrixMembership (e ▸ valuationBound) f
    have m₁ := e ▸ matrixMemSubalgebraMatrix (K := ℚ_[l]) m₀
    have n₀ := norm_ne_zero_iff.1 (k.trans_ne (norm_ne_zero_iff.2 n))
    obtain ⟨t, w⟩ := L.existsMvPolynomialTotalDegree (G.supportLeLog l valueEqZero_22) P j m₁ n₀ fun a k a0 => by
      rw [show (matrixInProof_10 ℚ_[l] (x.map f)).map P.j = matrixInProof_10 ℂ (x.map f) from Matrix.ext fun _ _ => map_ratCast P.j _] at k
      refine existsMvPolynomialTotalDegree r l a P.O ⟨_, (x.map f).charpoly_monic.ne_zero, ?_⟩ a0 (addBound_2 _ m₀ a k) Fact.out h ?_
      · rw [← Polynomial.eval_map_algebraMap, ← charpoly_map]
        exact mem_spectrum_iff_isRoot_charpoly.1 k
      rw [← inv_inv (l : ℂ), map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using (Fact.out : l.Prime).ne_zero), ← not_le,
        P.O.valuation_le_one_iff, ← map_natCast P.j, ← map_inv₀, P.int, norm_inv, Padic.norm_p, inv_inv, not_le]
      exact_mod_cast (Fact.out : l.Prime).one_lt
    obtain ⟨d, -, -, -, q⟩ := cardEqDet (I.pm j)
    refine ⟨t, (q t _ valuationBound.1 n).2.trans (Eq.trans (congrArg _ ?_) ((q t _ m₁.1 n₀).2.symm.trans w))⟩
    rw [Padic.norm_eq_zpow_neg_valuation n, Padic.norm_eq_zpow_neg_valuation n₀] at k
    exact (neg_injective (zpow_right_injective₀ (Nat.cast_pos.2 (Fact.out : l.Prime).pos)
      (Nat.cast_ne_one.2 (Fact.out : l.Prime).ne_one) k)).symm)
  obtain ⟨q, e₃⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (Fintype.card (idealMvPowerSeries_2 g))
    (Fintype.card (Fin (Fintype.card (idealMvPowerSeries_2 g)) → Fin (Fintype.card (idealMvPowerSeries_2 g) + 1))))
  convert powIdentity_38 (natCast_mem _ (q * t)) (mul_mem b (mul_mem (c₁.int l).1.1 (mul_mem this (c₁.int l).1.2))) using 1
  simp only [matrixIdentity_83, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one, smul_smul, e₃, e₂]
  congr 1
  push_cast; ring⟩

end PureShimura.SymplecticEmbeddings.CastNeOneIsOpenSphereTheory
