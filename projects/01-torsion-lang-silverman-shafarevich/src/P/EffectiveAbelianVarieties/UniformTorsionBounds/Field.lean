import P.EffectiveAbelianVarieties.UniformTorsionBounds.MulVecSingleOneOfReal
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.CastGtNeSec
import P.EffectiveAbelianVarieties.AnalyticCones.MatrixFromCols
import P.EffectiveAbelianVarieties.RiemannForms.FlatLeCard
import P.PureShimuraVarieties.SymplecticEmbeddings.MulKroneckerMulFromBlocksMultiply

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.TransposeMulSingleOneDotProductTheory
open Matrix ChartsAndUniformization ThetaCharacteristics.K subgroupInProof_3 AlgebraicNumberSetting AllData ThetaConstants ThetaConstants.repEqZero Module
open SiegelModularVarieties (idealMvPowerSeries_2)
variable {K M : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g l h : ℕ} {X : Ab M e ε (Fin g)}
  {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {α : Type} [Fintype α] [DecidableEq α] {P : Matrix (Fin g) α ℂ} {j : Matrix α α ℝ}
  {v : (Fin g → ℂ) →+ EncArrTopEncData A e} {t : (α → ℚ) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A}

variable (P j v t) in
structure IsNeronIsProperCondition : Prop where
  lin : P * j.map Complex.ofReal = Complex.I • P
  inj : Function.Injective fun x : α → ℝ => P *ᵥ fun i => (x i : ℂ)
  ker : ∀ z, v z = 0 → ∃ m : α → ℤ, z = P *ᵥ fun i => (m i : ℂ)
  tor : ∀ q, Pt.map A e rfl (t q) = v (P *ᵥ fun i => (q i : ℂ))
  exp : ∀ U (s : Fin g → _) (u : _ →+ EncArrTopEncData A e), OpensSurjSurjectiveData (U := U) s u → ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z)
  card : Fintype.card α = g + g

omit [DecidableEq α] in
theorem mvPowerSeriesEqFinsupp (b : KerIsOfFinAddOrderRangeKerData A X π) (y : IsNeronIsProperCondition P j v t) : ∃ (T : ZmultiplesCarrier (Fin g) ≃ₗ[ℚ] (α → ℚ)) (N : Matrix _ _ ℂ),
    ∀ a, π a = t (T a) ∧ (P *ᵥ fun i => (T a i : ℂ)) = N *ᵥ mapsToIdentity X.Ω (existsEncArr a) := by
  obtain ⟨j', tr, hπ⟩ := b.analyticAtGtPolynomial
  obtain ⟨U, s, u, N, x, -, hj⟩ := tr.exp
  obtain ⟨T₀, h₀⟩ := y.exp U s u x
  have w : ∀ a, v ((T₀ * N) *ᵥ mapsToIdentity X.Ω (existsEncArr a)) = Pt.map A e rfl (π a) := fun a => by
    rw [hπ, hj, h₀, mulVec_mulVec]
  have key : ∀ a, ∃ q : α → ℚ, (P *ᵥ fun i => (q i : ℂ)) = (T₀ * N) *ᵥ mapsToIdentity X.Ω (existsEncArr a) := fun a => by
    obtain ⟨d, d0, hd⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    obtain ⟨m, m0, hm⟩ := b.ker.2
    obtain ⟨z, hz⟩ := y.ker ((m * d) • (T₀ * N) *ᵥ mapsToIdentity X.Ω (existsEncArr a)) (by
      rw [map_nsmul, w, ← map_nsmul, ← map_nsmul, mul_smul, hm _ hd, map_zero])
    have n : ((m * d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero m0 d0)
    refine ⟨fun i => z i / (m * d : ℕ), smul_right_injective _ n ?_⟩
    beta_reduce
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hz, ← mulVec_smul]
    congr 1
    ext i
    rw [Pi.smul_apply, nsmul_eq_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, mul_div_cancel₀ _ n]
  choose T hT using key
  have add : ∀ a a', T (a + a') = T a + T a' := fun a a' => by
    have : (fun i => (T (a + a') i : ℝ)) = fun i => ((T a + T a') i : ℝ) := y.inj (by
      simp only [Complex.ofReal_ratCast, Pi.add_apply, Rat.cast_add, Complex.ofReal_add]
      rw [hT, ← Pi.add_def, mulVec_add, hT, hT, ← mulVec_add]
      congr 1
      ext i
      simp [mapsToIdentity, existsEncArr, ThetaCharacteristics.K.ofRealIdentity, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      ring)
    exact funext fun i => Rat.cast_injective (congrFun this i)
  let T' := (AddMonoidHom.mk' T add).toRatLinearMap
  have p : ∀ a, π a = t (T' a) := fun a => injectiveInProof_3 A e rfl (by rw [← w, y.tor]; exact congrArg v (hT a).symm)
  refine ⟨T'.linearEquivOfInjective ((injective_iff_map_eq_zero _).2 fun a o => ?_) (by simp [y.card]), _,
    fun a => ⟨p a, hT a⟩⟩
  obtain ⟨a, rfl⟩ := co.surjective a
  rw [co.map_eq_zero_iff]
  ext i
  by_contra n
  have : (2 * a i)⁻¹ • co a ∈ ChartsAndUniformization.submoduleInProof_19 _ := b.ker.1 (by rw [AddMonoidHom.mem_ker, p, map_smul, o, smul_zero, map_zero])
  rw [← map_smul, iffSubmodule] at this
  obtain ⟨m, hm⟩ := this
  exact mulMemOfReal n _ (congrFun hm i)

theorem sMemEval [NumberField K] [NumberField M] (torsionPoints_4 : EvalDetLogCondition) {W : SiegelModularVarieties.Pt h} {φ : Fin 8 → ZmultiplesCarrier (Fin h) →ₗ[ℚ] ZmultiplesCarrier (Fin g)}
    (z : subfieldInProof_2 X π W φ l) {k : SiegelModularVarieties.MumfordTateBounds.snocLast} (L : EvenAevalIdentityValuationData (TorsionPoints.subgroupRingAut k) α) (y : IsNeronIsProperCondition P L.j v t) (hh : h = 4 * Fintype.card α)
    (γ : TorsionPoints.subgroupRingAut k → DualCondition K) (hγ : ∀ σ x, e ((γ σ).1 x) = σ.1 (e x)) (natDegreeEqQ : ∀ σ, KInProof ε π φ (γ σ))
    (law : ∀ σ (N : ℕ+) (m m' : α → ℤ), γ σ • t (fun i => m i / N) = t (fun i => m' i / N) →
      fractionRingAlgebraMap N (L.ρ σ) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)) : intermediateFieldMatrix k L := by
  obtain ⟨T, N₀, hT⟩ := mvPowerSeriesEqFinsupp z.factorialBoundIdentity y
  obtain ⟨c, θ, minpolyIdentity, lw⟩ := z.castGtNeSec
  let ψ (i : Fin 8) := LinearMap.toMatrix' (T.toLinearMap ∘ₗ φ i ∘ₗ co.toLinearMap)
  obtain ⟨D, D0Impl, fderivEqZero_2⟩ := PureShimura.SymplecticEmbeddings.valuePos_45 (of fun (p : Fin 8 × α) k => ψ p.1 p.2 k)
  obtain ⟨B, hB⟩ := fderivEqZero_2.ex
  have D' : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 D0Impl.ne'
  obtain ⟨f, hf⟩ : ∃ f : Fin 8 → Matrix α (idealMvPowerSeries_2 h) ℤ, ∀ i x, adjoinEqA ℚ (f i) *ᵥ x = T (φ i (co ((D : ℚ) • x))) :=
    ⟨fun i => of fun a k => B (i, a) k, fun i x => by
      have : adjoinEqA ℚ (of fun a k => B (i, a) k) = (D : ℚ) • ψ i := by ext a k; exact congrFun (congrFun hB (i, a)) k
      rw [this, smul_mulVec, ← mulVec_smul, LinearMap.toMatrix'_mulVec]; rfl⟩
  clear hB fderivEqZero_2
  obtain ⟨S, hS⟩ : ∃ S : Matrix (idealMvPowerSeries_2 g) α ℚ, ∀ i x, co ((S * adjoinEqA ℚ (f i)) *ᵥ x) = φ i (co x) :=
    ⟨LinearMap.toMatrix' ((D : ℚ)⁻¹ • (co.symm.toLinearMap ∘ₗ T.symm.toLinearMap)), fun i x => by
      rw [← mulVec_mulVec, hf, LinearMap.toMatrix'_mulVec]
      simp [smul_smul, D']⟩
  refine ⟨h, W, Sᵀ * J (Fin g) ℚ * S, f, hh, z.sg, ?_, ?_, fun i => ?_, fun σ => ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · exact cardEqT fun x x' => by simpa only [← inrIdentityDotProductEq, hS] using z.iso.sum (co x) (co x')
  · obtain ⟨N, hN⟩ := z.iso.lin i
    exact natDegreeNeEval z.sg y.lin y.inj (N := N₀ * N) (D := D) fun x => by rw [hf, (hT _).2, hN, matrixIdentity_279, mulVec_mulVec _ N₀]
  choose! U hU using lw _ (natDegreeEqQ σ)
  obtain ⟨u, mk, hu⟩ := logLeLogHeight minpolyIdentity (hγ σ) U (fun N n => (hU N n).1) fun N N' n d a m => z.low _ fun i => by
    rw [map_sub, map_sub, ← (hU N (ne_zero_of_dvd_ne_zero n d)).2 a m, ← (hU N' n).2 a (NatCastPosMemZmultiplesIffTheory.up d m), sub_self]
  obtain ⟨V, hV⟩ := lift torsionPoints_4 mk
  refine ⟨V, ⟨u, mk, hV⟩, fun i => integralIdentityIdentity_2 hV fun N x => law σ N _ _ ?_⟩
  have := (hU N N.2.ne').2 _ (submoduleMembership_100 dvd_rfl N.2.ne' (D • x)) i
  have s : ∀ x : idealMvPowerSeries_2 h → ℤ, π (φ i (co fun k => ((D • x) k : ℚ) / (N : ℕ))) = t fun k => (f i *ᵥ x) k / N := fun x => by
    have : (fun k => ((D • x) k : ℚ) / (N : ℕ)) = (D : ℚ) • fun k => (x k : ℚ) / (N : ℕ) := by
      ext k; simp [mul_div_assoc]
    rw [(hT _).1, this, ← hf, ← castInProof_20]
  rw [← hu N N.2.ne', ← castInProof_20, mulVec_smul] at this
  exact ((congrArg (γ σ • ·) (s x)).symm.trans this).trans (s _)

theorem field [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : AllData.dim A = g) : ∃ k : SiegelModularVarieties.MumfordTateBounds.snocLast, FiniteDimensional ℚ k ∧
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * 16 * finrank ℚ K ∧ (∀ x : K, e x ∈ k) ∧
      ∀ γ : DualCondition K, (∀ x, e x ∈ k → γ.1 x = x) → ThetaConstants.repEqZero.subgroupRingAut A ε γ := by
  have one : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, logInProof_16, -⟩ := BotLtDvdMulTheory.zIdentity_5 (K := K) (by norm_num) one
  have h8Impl : 8 ≠ 0 := by norm_num
  have fin := E3.nsmulAddMonoidHomInProof ChartsAndUniformization.finInf A h8Impl
  obtain ⟨K₂, _, le₂, logSubmatrixDet, hSpecMapEqCover⟩ := BotLtDvdMulTheory.yIdentity_2
    ((DistribMulAction.toAddMonoidEnd (DualCondition K) (AllData.MatrixMvPolynomialMatrixZeroLocus A)).comp (AlgebraicNumberSetting.finrankBound le₁)) fin (d ▸ (ChartsAndUniformization.finInf _ A _ h8Impl).2.le)
    ((E3.pIdentity_2 fin).imp fun S k γ => k (AlgebraicNumberSetting.finrankBound le₁ γ))
  have q := (K₂.equivMap e.toRatAlgHom).toLinearEquiv
  refine ⟨K₂.map e.toRatAlgHom, q.finiteDimensional, ?_, fun x => ⟨x, le₂ (le₁ x.2), rfl⟩, fun γ f => ?_⟩
  · rw [← q.finrank_eq, mul_assoc, mul_comm 16]
    exact logSubmatrixDet.trans (Nat.mul_le_mul_left _ logInProof_16)
  have f' : ∀ x ∈ K₂, γ.1 x = x := fun x m => f x ⟨x, m, rfl⟩
  exact ⟨(hSpecMapEqCover ⟨γ.1, fun x m => f' x (le₂ m)⟩).1 f', f' _ (le₂ hζ)⟩

end TorsionPoints.P.TransposeMulSingleOneDotProductTheory
