import P.PureShimuraVarieties.SymplecticEmbeddings.Rules
import P.PureShimuraVarieties.SymplecticEmbeddings.Den

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings.FactPrimeTwoIntroLeftTheory
open Matrix BinaryPolynomialImpl Filter Topology IntermediateField
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 ofRealIdentity derivationInProof)

section
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem pp (k : ℕ) : 0 < l ^ k := pow_pos (Fact.out : l.Prime).pos k
def matrixInProof_25 (u : ℕ → Matrix ι ι ℤ) (V : Matrix ι ι ℚ_[l]) : Prop :=
  ∀ d, 0 < d → Tendsto (fun k => matrixInProof_62 l (u (d * l ^ k))) atTop (𝓝 V)
theorem matrixInProof_25.ackMembership {u : ℕ → Matrix ι ι ℤ} {V : Matrix ι ι ℚ_[l]} (h : matrixInProof_25 u V) :
    Tendsto (fun k => matrixInProof_62 l (u (l ^ k))) atTop (𝓝 V) := by simpa only [one_mul] using h 1 one_pos
variable (l) in
theorem subringMatrixMembership {u u' : ℕ → Matrix ι ι ℤ} (h : ∀ N N' : ℕ, 0 < N' → N ∣ N' → ∀ i j, (N : ℤ) ∣ (u N - u N') i j)
    (h' : ∀ N N' : ℕ, 0 < N' → N ∣ N' → ∀ i j, (N : ℤ) ∣ (u' N - u' N') i j)
    (e : ∀ N : ℕ, 0 < N → ∀ i j, (N : ℤ) ∣ (u' N * u N - 1) i j) :
    ∃ V : (Matrix ι ι ℚ_[l])ˣ, (V.1 ∈ subringMatrix_5 l ∧ V⁻¹.1 ∈ subringMatrix_5 l) ∧ matrixInProof_25 u V.1 ∧ matrixInProof_25 u' V⁻¹.1 := by
  obtain ⟨V, m, a⟩ := tendstoGtMatrix_16 l h
  obtain ⟨V', m', a'⟩ := tendstoGtMatrix_16 l h'
  have e1 : V' * V = 1 := limsupENNRealIdentity (A := fun k => u' (l ^ k) * u (l ^ k)) (B := fun _ => 1)
    (by simp only [map_mul]; exact (matrixInProof_25.ackMembership a').mul (matrixInProof_25.ackMembership a)) (by simp only [map_one]; exact tendsto_const_nhds)
    fun k => e _ (pp k)
  exact ⟨⟨V, V', mul_eq_one_comm.1 e1, e1⟩, ⟨m, m'⟩, a, a'⟩
theorem tendstoGtMatrix_14 {A B : ℕ → Matrix ι ι ℤ} {X : Matrix ι ι ℚ_[l]} (a : Tendsto (fun k => matrixInProof_62 l (A k)) atTop (𝓝 X))
    (h : ∀ k i j, ((l ^ k : ℕ) : ℤ) ∣ (A k - B k) i j) : Tendsto (fun k => matrixInProof_62 l (B k)) atTop (𝓝 X) := by
  have : Tendsto (fun k => matrixInProof_62 l (A k - B k)) atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendstoGtEval_2 fun k => h k i j
  simpa only [map_sub, sub_sub_cancel, sub_zero] using a.sub this
theorem tendstoGtAtTop_91 {A : ℕ → Matrix ι ι ℤ} {X : Matrix ι ι ℚ_[l]} (h : Tendsto (fun k => matrixInProof_62 l (A k)) atTop (𝓝 X)) {a : ι → ℤ}
    {b : ℕ → ι → ℤ} {d : ℕ} (c : ∀ k i, ((d * l ^ k : ℕ) : ℤ) ∣ (A k *ᵥ a - b k) i) :
    Tendsto (fun k i => (b k i : ℚ_[l])) atTop (𝓝 (X *ᵥ fun i => (a i : ℚ_[l]))) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  have := (tendsto_finset_sum Finset.univ fun j _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j).mul_const (a j : ℚ_[l])).sub
    (tendstoGtEval_2 fun k => (Int.natCast_dvd_natCast.2 (Dvd.intro_left d rfl)).trans (c k i))
  simpa [mulVec, dotProduct] using this
theorem totalDegreeEqAeval (V : (Matrix ι ι ℚ_[l])ˣ) : ∃ γ : (Matrix ι ι ℚ)ˣ, ∀ a b, V.1 * matrixInProof_10 _ a = matrixInProof_10 _ b * V.1 → γ.1 * a * γ⁻¹.1 = b := by
  obtain ⟨φ, h⟩ := matrixMemO (Padic.denseRange_ratCast l) V.1 (O := {x | x.det ≠ 0})
    ((isOpen_ne_fun continuous_id.matrix_det continuous_const).mem_nhds ((isUnit_iff_isUnit_det _).1 V.isUnit).ne_zero)
  obtain ⟨γ, e⟩ : IsUnit (V.1.map φ) := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => h (by
    rw [← RingHom.map_det, z, map_zero]))
  exact ⟨γ, fun a b k => by rw [Units.mul_inv_eq_iff_eq_mul, e, ← algebraMapEqMul_3, k, algebraMapEqMul_2]⟩

variable {D : Dt} {g : ℕ} {U U' : CoeffConstantZeroCondition D.n} {u : ℕ → FlipCondition D.n ℤ} {v : ℕ → matrixSymplecticGroup g ℤ} {w : FlipCondition D.n ℚ_[l]} {V : matrixSymplecticGroup g ℚ_[l]}
theorem prodEqZero (h : matrixInProof_25 v V) {a b : matrixSymplecticGroup g ℚ} (k : SiegelModularVarieties.SrcSubMembershipConstSrcData v v a b) : V * matrixInProof_10 _ a = matrixInProof_10 _ b * V := by
  obtain ⟨d, A, B, p, e1, e2, c⟩ := k
  have : V * matrixInProof_62 l A = matrixInProof_62 l B * V := limsupENNRealIdentity (A := fun k => v (l ^ k) * A) (B := fun k => B * v (l ^ k))
    (by simp only [map_mul]; exact h.ackMembership.mul_const _) (by simp only [map_mul]; exact h.ackMembership.const_mul _) fun k => c _ (pp k)
  rw [← matrixIdentity_611, ← matrixIdentity_611, show idealEqTop A = _ from e1, show idealEqTop B = _ from e2, matrixIdentity_83, matrixIdentity_83, mul_smul_comm, smul_mul_assoc] at this
  exact smul_right_injective _ (by exact_mod_cast p.ne') this
theorem cenImpl {σ : ℂ ≃+* ℂ} {τ τ' : Pt g} (m : SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ' v) (h : matrixInProof_25 v V) (X : matrixSymplecticGroup g ℚ_[l]) :
    ringHomEqSupport V * V * X = X * (ringHomEqSupport V * V) := by
  choose κ _ c using fun k => m.mul (l ^ k) (pp k)
  have hvSurjective : matrixInProof_62 l (J (Fin g) ℤ) = J (Fin g) ℚ_[l] := Matrix.map_J _ _
  have t : Tendsto (fun k => matrixInProof_62 l ((v (l ^ k))ᵀ * J (Fin g) ℤ * v (l ^ k))) atTop (𝓝 (Vᵀ * J (Fin g) ℚ_[l] * V)) := by
    simp only [map_mul, hvSurjective]
    exact (((continuous_id.matrix_transpose.tendsto V).comp h.ackMembership).mul_const _).mul h.ackMembership
  have t2 := (tendstoGtMatrix_14 t c).const_mul (-J (Fin g) ℚ_[l])
  have e : ∀ k, -J (Fin g) ℚ_[l] * matrixInProof_62 l (κ k • J (Fin g) ℤ) = κ k • 1 := fun k => by
    rw [map_zsmul, hvSurjective, mul_smul_comm, neg_mul, J_squared, neg_neg]
  simp only [e] at t2
  rw [show ringHomEqSupport V * V = -J (Fin g) ℚ_[l] * (Vᵀ * J (Fin g) ℚ_[l] * V) by simp only [ringHomEqSupport, mul_assoc]]
  exact tendsto_nhds_unique (t2.mul_const X) ((t2.const_mul X).congr fun k => by
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
theorem aevalIff_3 (h : matrixInProof_25 u w) (c : SupportMonomialCondition u U U') : ∀ x ∈ submoduleInProof_103 U ℚ_[l], w *ᵥ x ∈ submoduleInProof_103 U' ℚ_[l] := by
  refine submoduleLeP_2 (P := (submoduleInProof_103 U' ℚ_[l]).comap w.mulVecLin) one_pos fun a m => ?_
  choose b b1Impl b2Impl using fun k => c (1 * l ^ k) (mul_pos one_pos (pp k)) a m
  rw [one_smul]
  exact (Submodule.closed_of_finiteDimensional (submoduleInProof_103 U' ℚ_[l])).mem_of_tendsto (tendstoGtAtTop_91 (h 1 one_pos) b2Impl)
    (Eventually.of_forall fun k => Submodule.subset_span ⟨_, b1Impl k, funext fun i => Rat.cast_intCast _⟩)
theorem matrixIdentity_1044 {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {A : matrixSymplecticGroup g ℤ} {d : ℕ} {a : MatrixMvPolynomialCondition D.n ℤ} (h : derivationInProof A = (d : ℚ) • ρ (zeroLocusGt a)) :
    matrixInProof_62 l A = (d : ℚ_[l]) • matrixInProof_30 ρ _ fun i => (a i : ℚ_[l]) := by
  rw [← matrixIdentity_611, show idealEqTop A = _ from h, matrixIdentity_83, Rat.cast_natCast,
    show (fun i => (a i : ℚ_[l])) = fun i => (zeroLocusGt a i : ℚ_[l]) from funext fun i => (Rat.cast_intCast _).symm, matrixEqCast]
  rfl
theorem valuationLtOne_9 (hw : matrixInProof_25 u w) (hV : matrixInProof_25 v V) {ρ ρ' : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} (c : SupportMonomialCondition u U U') {d : ℕ} (p : 0 < d)
    (H : ∀ N : ℕ, 0 < N → ∀ a b (A B : matrixSymplecticGroup g ℤ), zeroLocusGt a ∈ U → zeroLocusGt b ∈ U' → (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) →
      derivationInProof A = (d : ℚ) • ρ (zeroLocusGt a) → derivationInProof B = (d : ℚ) • ρ' (zeroLocusGt b) → SiegelModularVarieties.CoreCondition N (v N * A) (B * v N)) :
    ∀ x ∈ submoduleInProof_103 U ℚ_[l], V * matrixInProof_30 ρ _ x = matrixInProof_30 ρ' _ (w *ᵥ x) * V := by
  obtain ⟨e, q, R⟩ := derivationIdentity_69 ρ
  obtain ⟨e', q', R'⟩ := derivationIdentity_69 ρ'
  refine submoduleLeP_2 (P := LinearMap.eqLocus (LinearMap.mulLeft _ V ∘ₗ matrixInProof_30 ρ _) (LinearMap.mulRight _ V ∘ₗ matrixInProof_30 ρ' _ ∘ₗ w.mulVecLin))
    (mul_pos q q') fun a m => ?_
  change V * matrixInProof_30 ρ _ _ = matrixInProof_30 ρ' _ (w *ᵥ _) * V
  choose b b1Impl b2Impl using fun k => c (d * l ^ k) (mul_pos p (pp k)) a m
  obtain ⟨A, hA⟩ := R (e * e') d a (Dvd.intro _ rfl)
  choose B hB using fun k => R' (e * e') d (b k) (Dvd.intro_left _ rfl)
  have b3Impl : ∀ k i, ((d * l ^ k : ℕ) : ℤ) ∣ (u (d * l ^ k) *ᵥ (e * e') • a - (e * e') • b k) i := fun k i => by
    rw [mulVec_smul, ← smul_sub, Pi.smul_apply, nsmul_eq_mul]; exact (b2Impl k i).mul_left _
  have t := ((((matrixInProof_30 ρ' ℚ_[l]).continuous_of_finiteDimensional.tendsto _).comp (tendstoGtAtTop_91 (hw d p) b3Impl)).const_smul (d : ℚ_[l])).mul hV.ackMembership
  have := limsupENNRealIdentity (A := fun k => v (l ^ k) * A) (B := fun k => B k * v (l ^ k))
    (by simp only [map_mul]; exact hV.ackMembership.mul_const _) (t.congr fun k => by rw [map_mul, matrixIdentity_1044 (hB k)]; rfl) fun k =>
      H _ (pp k) _ _ _ _ (by rw [castMulInrBoundEq]; exact U.smul_mem _ m) (by rw [castMulInrBoundEq]; exact U'.smul_mem _ (b1Impl k)) (b3Impl k) hA (hB k)
  rw [matrixIdentity_1044 hA, mul_smul_comm, smul_mul_assoc] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 p.ne') this
end

theorem cjImpl (a1 : SiegelModularVarieties.FromBlocksUCondition) (a3 : SiegelModularVarieties.CoreConditionToRCondition) (univPiFinset : AdelicGaloisAction.ArithmeticActionSpanBoundCondition) (coeffIffRange : CoreConditionCondition) (matrixInProof_26 : AdelicGaloisAction.ValuationPrimesExpSymCondition) (algebraMapEqSingle : SubfieldSubringCondition_2) (S : EvenAevalIdentityValuationData) : idealInProof_17 S := fun D g => by
  obtain ⟨ζ, existsEqNegOfNatSmul, mk⟩ := existsIsIntegralCoreCondition a1 g
  obtain ⟨_, algebraMapEqSingle⟩ := algebraMapEqSingle D g
  have := adjoin.finiteDimensional existsEqNegOfNatSmul
  refine ⟨Module.finrank ℚ ℚ⟮ζ⟯, fun y U ρ τ i un k hk => ?_⟩
  have := hk.2.1
  refine ⟨ℚ⟮ζ⟯ ⊔ k, le_sup_right, inferInstance, finrank_sup_le _ k, fun σ s => ?_⟩
  obtain ⟨u, mu⟩ := (univPiFinset D _ k y hk).2.1 σ fun a m => s a (le_sup_right (b := k) m)
  obtain ⟨τ', v, mv, c3Impl⟩ := mk σ (s _ (le_sup_left (b := k) (mem_adjoin_simple_self _ _))) τ un.re.2.1
  obtain ⟨U', ρ', re, caImpl, d, p, H⟩ := coeffIffRange S D g U ρ σ y y u τ τ' v un.re mu mv c3Impl
  obtain ⟨u', mu', valuationEqOne_8⟩ := (S.C D).inv _ _ _ _ mu
  obtain ⟨⟨v', hCardEqBy_5, lieLeNorm⟩, en⟩ := a3 g σ τ τ' v mv
  choose V Vleft Vright _ using fun (l : ℕ) (_ : Fact l.Prime) => subringMatrixMembership l mv.zModIdentity hCardEqBy_5.zModIdentity lieLeNorm
  choose w w1Impl w2Impl submoduleExpSym using fun (l : ℕ) (_ : Fact l.Prime) =>
    subringMatrixMembership l ((S.C D).wf _ _ _ _ mu).2.2.2.1 ((S.C D).wf _ _ _ _ mu').2.2.2.1 valuationEqOne_8
  have c1 := matrixInProof_26 _ _ _ _ _ _ mu un.re.1
  have c2 := matrixInProof_26 _ _ _ _ _ _ mu' un.re.1
  have f := Nat.fact_prime_two
  have le : U ≤ U' := fun x m => xMemU_2 (K := ℚ_[2]) (by
    have := aevalIff_3 (w2Impl 2 f) caImpl _ (aevalIff_3 (submoduleExpSym 2 f) c2 _ (Submodule.subset_span ⟨x, m, rfl⟩))
    rwa [mulVec_mulVec, Units.mul_inv, one_mulVec] at this)
  obtain ⟨γ, hγ⟩ := totalDegreeEqAeval (V 2 f)
  have k : ∀ b ∈ rulesImpl U ρ i, (∀ l h, (V l h).1 * matrixInProof_10 _ b = matrixInProof_10 _ (γ.1 * b * γ⁻¹.1) * (V l h).1) ∧
      matrixInProof_10 ℝ (γ.1 * b * γ⁻¹.1) * ofRealIdentity τ' = ofRealIdentity τ' * matrixInProof_10 ℝ (γ.1 * b * γ⁻¹.1) := fun b m => by
    obtain ⟨b', k1Impl, k2Impl⟩ := en b ((algebraMapEqSingle y U ρ τ i un).cBImpl b m).1.symm
    rw [hγ b b' (prodEqZero (Vright 2 f) k1Impl)]
    exact ⟨fun l h => prodEqZero (Vright l h) k1Impl, k2Impl.symm⟩
  refine ⟨⟨τ', ρ', γ, fun l h => V l h, fun l h => w l h, ⟨un.re.1, re.2.1, re.2.2.1.mono le,
    fun x m => ⟨(re.2.2.2.1 x (le m)).1, fun x' m' => (re.2.2.2.1 x (le m)).2 x' (le m')⟩,
    re.2.2.2.2.imp fun r h => ⟨h.1, fun x m => h.2 x (Submodule.span_mono (Set.image_mono le) m)⟩⟩,
    fun b m => ⟨(k b m).2, (hγ _ _ ?_).symm⟩, fun l h => ⟨Vleft l h, w1Impl l h⟩, fun l h b m => (k b m).1 l h,
    fun l h x m => ⟨⟨aevalIff_3 (w2Impl l h) c1 x m, aevalIff_3 (submoduleExpSym l h) c2 x m⟩, valuationLtOne_9 (w2Impl l h) (Vright l h) caImpl p H x m⟩⟩, v, mv⟩
  have e : ringHomEqSupport (V 2 f)⁻¹.1 * ringHomEqSupport (V 2 f).1 = 1 := by rw [← totalDegreeLeC, Units.mul_inv, singleEqDiagonal_2]
  rw [matrixIdentity_181, matrixIdentity_181, ← one_mul ((V 2 f).1 * _), ← one_mul (ringHomEqSupport _ * (V 2 f).1), ← e, mul_assoc, mul_assoc, ← mul_assoc (ringHomEqSupport (V 2 f).1),
    cenImpl mv (Vright 2 f), ← mul_assoc (ringHomEqSupport (V 2 f).1), mulIdentity_222 ((k b m).1 2 f) rfl rfl, mul_assoc]

end PureShimura.SymplecticEmbeddings.FactPrimeTwoIntroLeftTheory
