import P.PureShimuraVarieties.SymplecticEmbeddings.Rules
import P.PureShimuraVarieties.SymplecticEmbeddings.Subring

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings.MvPolynomialTotalDegreeCondition_6
open Matrix PureShimura.L BinaryPolynomialImpl
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 ofRealIdentity matrixInProof_17 pNeEval)
variable {D : Dt} {g : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : Pt g} {i : matrixSymplecticGroup g ℚ}
  {l : ℕ} [Fact l.Prime] {m M : ℕ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Subring ℚ}
theorem matrixEqX_10 (x : Matrix ι ι ℚ) : matrixInProof_10 ℚ x = x := by ext; simp
theorem sumEqOne_4 {B : Subalgebra ℚ (Matrix ι ι ℚ)} {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ} (d : AddSubgroupCondition B.toSubmodule b b')
    (m : ∀ j, b j ∈ Γ.matrix ∧ b' j ∈ Γ.matrix)
    (u : ∀ a : ℕ, a ≤ Fintype.card ι ^ 2 * (Fintype.card ι).factorial → (a : ℚ)⁻¹ ∈ Γ) :
    ∃ z ∈ Γ.matrix, z ∈ B ∧ (∀ a ∈ B, a * z = z * a) ∧ z * ∑ j, b j * b' j = 1 := by
  obtain ⟨z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := d.existsEqNegOfNatSmul
  have c : ∀ w, (∑ j, b j * b' j) * w = 0 → w = 0 := fun w e => by rw [← one_mul w, ← powMemAddSubmonoid, mul_assoc, e, mul_zero]
  obtain ⟨w, w1Impl, -, submoduleExpSym⟩ := adjoinEqZero (x := ∑ j, b j * b' j) (c := 1 * (Fintype.card ι).factorial) (fun t v n e => by
    rcases (d.toAffinePoint (K := ℂ)).adjoinEqA t with ⟨s, -, f⟩ | ⟨a, c, a1, c1, f⟩
    · refine (n ?_).elim
      simp only [← map_mul, ← map_sum] at f
      rw [← one_mulVec v, ← f, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← e]
      exact (congrArg _ (sub_self _)).trans (mulVec_zero _)
    · exact mulIdentityFactorial ⟨a, a1.2, by rw [f]; simp⟩ c1.1 c1.2) (by positivity) (fun w => c _) Γ
    (sum_mem fun j _ => mul_mem (m j).1 (m j).2) u
  obtain rfl : w = z := by
    rw [← mul_one w, ← mul_eq_one_comm.1 powMemAddSubmonoid, ← mul_assoc, ← sub_eq_zero.1 (c _ submoduleExpSym), one_mul]
  exact ⟨w, w1Impl, z1Impl, z2Impl, powMemAddSubmonoid⟩

end
theorem matrixMemSubringMatrix (h : TwoFamGenSymData y U ρ τ i m M) (n : ¬l ∣ m) {x : MatrixMvPolynomialCondition D.n ℚ_[l]} (a : x ∈ submoduleInProof_103 U ℚ_[l]) (b : ∀ j, x j ∈ PadicInt.subring l) :
    matrixInProof_30 ρ _ x ∈ subringMatrix_5 l := by
  have := matrixMembership_7 (Subring.mem_comap.1 (subringMembership_30 n)) (h.int l _ (.inr ⟨x, ⟨a, b⟩, rfl⟩))
  rwa [map_inv₀, map_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 h.pos.ne')] at this
theorem subInProof_38 (c : numberFieldHeight y U ρ i) {b} (m : b ∈ rulesImpl U ρ i) : matrixInProof_10 ℚ_[l] (c.γ.1 * b * c.γ⁻¹.1) = (c.V l).1 * matrixInProof_10 _ b * (c.V l)⁻¹.1 := by
  rw [c.vb l b m, Units.mul_inv_cancel_right]
theorem valuationLtOne_9 (c : numberFieldHeight y U ρ i) {x} (m : x ∈ U) : ∃ z ∈ submoduleInProof_103 U ℚ_[l], ((∀ j, x j ∈ subringInProof_37 l) → ∀ j, z j ∈ PadicInt.subring l) ∧
    matrixInProof_10 ℚ_[l] (c.ρ' x) = (c.V l).1 * matrixInProof_30 ρ _ z * (c.V l)⁻¹.1 := by
  have a := (c.valuationLtOne_9 l _ (Submodule.subset_span ⟨x, m, rfl⟩)).1.2
  refine ⟨_, a, fun h => subsemiringDepMemOfEqOfMemMem (c.int l).2.2 h, ?_⟩
  rw [(c.valuationLtOne_9 l _ a).2, mulVec_mulVec, Units.mul_inv, one_mulVec, Units.mul_inv_cancel_right]
  exact (matrixEqCast _ _ x).symm
theorem mvPolynomialNeAeval (c : numberFieldHeight y U ρ i) {b} (m : b ∈ rulesImpl U ρ i) {x} (p : x ∈ U) :
    c.γ.1 * b * c.γ⁻¹.1 * c.ρ' x = c.ρ' x * (c.γ.1 * b * c.γ⁻¹.1) := matrixIdentity_52 (K := ℚ_[2]) (by
  obtain ⟨z, a, -, e⟩ := valuationLtOne_9 (l := 2) c p
  have : matrixInProof_10 ℚ_[2] b * matrixInProof_30 ρ _ z = matrixInProof_30 ρ _ z * matrixInProof_10 ℚ_[2] b := LinearMap.eqOn_span
    (f := LinearMap.mulLeft _ (matrixInProof_10 ℚ_[2] b) ∘ₗ matrixInProof_30 ρ _) (g := LinearMap.mulRight _ (matrixInProof_10 ℚ_[2] b) ∘ₗ matrixInProof_30 ρ _)
    (Set.forall_mem_image.2 fun x p => show matrixInProof_10 ℚ_[2] b * matrixInProof_30 ρ _ _ = matrixInProof_30 ρ _ _ * matrixInProof_10 ℚ_[2] b by
      rw [matrixEqCast]
      exact (map_mul (matrixInProof_10 ℚ_[2]) _ _).symm.trans ((congrArg _ (m _ (.inr ⟨x, p, rfl⟩)).symm).trans (map_mul _ _ _))) a
  rw [map_mul, map_mul _ (c.ρ' x), subInProof_38 c m, e]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc (matrixInProof_10 _ b), this, mul_assoc])
theorem residueEqZero (l1 : SiegelModularVarieties.coefficientNormImpl) (tendstoGtAtTop : SubmoduleMatrixCondition_6) (h : Real D U ρ y τ) {Γ : Subring ℚ} (m : ∀ x ∈ U, (∀ j, x j ∈ Γ) → ρ x ∈ Γ.matrix) :
    subsemiringMvPolynomial y U Γ ρ :=
  ⟨fun x e => (h.2.2.2.1 x e).2, ⟨_, ((l1 g).1 τ h.2.1).2.2.1, fun x e => (tendstoGtAtTop D g U ρ y τ h x e).1⟩, m⟩

theorem matrixInProof_12 (l1 : SiegelModularVarieties.coefficientNormImpl) (tendstoGtAtTop : SubmoduleMatrixCondition_6) (h : TwoFamGenSymData y U ρ τ i m M) (n : ¬l ∣ m) (c : numberFieldHeight y U ρ i) : subsemiringMvPolynomial y U (subringInProof_37 l) c.ρ' :=
  residueEqZero l1 tendstoGtAtTop c.re fun x e o => by
    obtain ⟨z, a, b, f⟩ := valuationLtOne_9 (l := l) c e
    show matrixInProof_10 ℚ_[l] _ ∈ subringMatrix_5 l
    rw [f]; exact mul_mem (mul_mem (c.int l).1.1 (matrixMemSubringMatrix h n a (b o))) (c.int l).1.2
theorem submoduleSubsetSpan (l1 : SiegelModularVarieties.coefficientNormImpl) (tendstoGtAtTop : SubmoduleMatrixCondition_6) (h : TwoFamGenSymData y U ρ τ i m M) (n : ¬l ∣ m) : subsemiringMvPolynomial y U (subringInProof_37 l) ρ := residueEqZero l1 tendstoGtAtTop h.un.re fun x e o =>
  (congrArg (· ∈ subringMatrix_5 l) (matrixEqCast ρ _ x)).mp (matrixMemSubringMatrix h n (Submodule.subset_span ⟨x, e, rfl⟩) o)
theorem elimInProof_5 (c : numberFieldHeight y U ρ i) {b} (e : b ∈ rulesImpl U ρ i) (o : b ∈ (subringInProof_37 l).matrix) : c.γ.1 * b * c.γ⁻¹.1 ∈ (subringInProof_37 l).matrix := by
  show matrixInProof_10 ℚ_[l] _ ∈ subringMatrix_5 l
  rw [subInProof_38 c e]; exact mul_mem (mul_mem (c.int l).1.1 o) (c.int l).1.2

theorem mvPolynomialIdentity_8 (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (l1 : SiegelModularVarieties.coefficientNormImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (tendstoGtAtTop : SubmoduleMatrixCondition_6) (r1 : SubfieldSubringCondition_2) : IsHomogeneousAevalCondition := fun D g => by
  obtain ⟨_, r1⟩ := r1 D g
  refine ⟨mvPolynomialBound D.n (Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) + Fintype.card (idealMvPowerSeries_2 g) ^ 2 * (Fintype.card (idealMvPowerSeries_2 g)).factorial + 2 +
    ∑ p : Fin D.n × Fin D.n, ((isKillingDistinct D.L ℚ)⁻¹ p.1 p.2).den, fun y U ρ τ i m M N h totalDegreeIffEval c₁ c₂ l _ n T hT => ?_⟩
  have u := fun (a : ℕ) e => show (a : ℚ)⁻¹ ∈ subringInProof_37 l from a.eq_zero_or_pos.elim (fun o => by simp [o]) fun o =>
    subringMembership_30 fun d => n (((d.trans (Nat.dvd_factorial o e)).mul_right _).mul_right _)
  have nm : ¬l ∣ m := fun d => n ((d.mul_left _).mul_right _)
  have hf := @mulMemOfReal (idealMvPowerSeries_2 g) _ _ D y U (subringInProof_37 l) (fun c => GaloisActionOnPoints.CosAddSinAddTheory.aIdentity_6 a2) addBound_3 dimInProof_2 h.un.re.1 N totalDegreeIffEval (subringMembership_30 fun d => n (d.mul_left _))
    (matrixIdentity_153 _ fun a e => u a (le_add_left e)) fun a e => u a (le_add_right (le_add_right (le_add_right e)))
  obtain ⟨π₀, p⟩ := hf (submoduleSubsetSpan l1 tendstoGtAtTop h nm) (submoduleSubsetSpan l1 tendstoGtAtTop h nm)
  obtain ⟨π, q⟩ := hf (matrixInProof_12 l1 tendstoGtAtTop h nm c₁) (matrixInProof_12 l1 tendstoGtAtTop h nm c₂)
  obtain ⟨b, b', d, bi⟩ := fieldIdentity (Γ := subringInProof_37 l) h.un.im.1 h.un.im.2.2 (h.int l _ (.inl rfl))
    (u 2 (le_add_right (le_add_left le_rfl))) rfl (r1 y U ρ τ i h.un).powBoundInProof_14 p
  obtain ⟨w, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20⟩ := sumEqOne_4 d bi fun a e => u a (le_add_right (le_add_right (le_add_left e)))
  obtain ⟨q1Impl, q2Impl, q3Impl⟩ := q T
  obtain ⟨f1, f2, f3Impl⟩ := eNNRealLeBall d w2Impl submoduleExpSym submoduleInProof_20 c₁.γ c₂.γ (π T) _ rfl
  refine ⟨_, ⟨⟨fun x e => f3Impl _ _ (q2Impl x e) (fun a o => mvPolynomialNeAeval c₁ o e) fun a o => mvPolynomialNeAeval c₂ o e, f1⟩,
    fun ψ k => (f2 ψ k.2).trans (q3Impl ψ k.1)⟩, ?_⟩
  have t : T ∈ (subringInProof_37 l).matrix := fun s t => by
    obtain ⟨a, e⟩ := hT s t
    exact e ▸ intCast_mem (subringInProof_37 l) a
  have k : ∀ j, c₂.γ.1 * b j * c₂.γ⁻¹.1 * π T * (c₁.γ.1 * (b' j * w) * c₁.γ⁻¹.1) ∈ (subringInProof_37 l).matrix := fun j =>
    Subring.mul_mem _ (Subring.mul_mem _ (elimInProof_5 c₂ (d.m' j).1 (bi j).1) (q1Impl t))
      (elimInProof_5 c₁ (Subalgebra.mul_mem _ (d.m' j).2 w2Impl) (Subring.mul_mem _ (bi j).2 w1Impl))
  have := Subring.sum_mem _ fun j (_ : j ∈ Finset.univ) => k j
  exact this

end PureShimura.SymplecticEmbeddings.MvPolynomialTotalDegreeCondition_6
