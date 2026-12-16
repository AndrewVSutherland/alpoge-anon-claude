import P.FunctionFieldValuations.IntegralClosures.YMemC

namespace Arithmetic.FunctionFieldValuations.TensorProductTmulTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial AevalAevalCTranscendentalIffTheory TensorProduct
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

noncomputable def zMod_84 (S : Set (OrderEmbOfFinCondition L W)) (C : Subring L) (h : ∀ V ∈ S, ∀ x ∈ C, x ∈ V.V) :
    C →+ ∀ V : S, V.1.AlgebraicClosureMvPolynomialCarrier where
  toFun x V := V.1.polynomialIdentity x
  map_zero' := funext fun V => V.1.polynomialIdentityEqZero
  map_add' x y := funext fun V => V.1.polynomialIdentityIdentity_2 (h _ V.2 _ x.2) (h _ V.2 _ y.2)

theorem polynomialIdentityEqResidue (V : OrderEmbOfFinCondition L W) (a : W) {x : L} (hx : x ∈ V.V) :
    V.polynomialIdentity (algebraMap K L a * x) = residue W a • V.polynomialIdentity x := by
  rw [V.polynomialIdentityIdentity ((V.above _).2 a.2) hx, V.polynomialIdentityEqAlgebraMap, Algebra.smul_def]

noncomputable def submoduleResidueField_2 (S : Set (OrderEmbOfFinCondition L W)) (s : Set L) (h : ∀ V ∈ S, ∀ x ∈ gen W.toSubring s, x ∈ V.V) :
    Submodule (ResidueField W) (∀ V : S, V.1.AlgebraicClosureMvPolynomialCarrier) :=
  { (zMod_84 S _ h).range with
    smul_mem' := by
      rintro c _ ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := residue_surjective c
      exact ⟨⟨_, mul_mem (algebraMapMemGen a.2) x.2⟩, funext fun V => polynomialIdentityEqResidue V.1 a (h _ V.2 _ x.2)⟩ }

theorem genIff_3 {S : Set (OrderEmbOfFinCondition L W)} {s : Set L} {h : ∀ V ∈ S, ∀ x ∈ gen W.toSubring s, x ∈ V.V}
    {y : ∀ V : S, V.1.AlgebraicClosureMvPolynomialCarrier} : y ∈ submoduleResidueField_2 S s h ↔ ∃ x ∈ gen W.toSubring s, ∀ V : S, V.1.polynomialIdentity x = y V :=
  ⟨fun ⟨x, e⟩ => ⟨x, x.2, congrFun e⟩, fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, funext e⟩⟩

theorem overIdentity {R : Subring K} (hR : R ≤ W.toSubring) {Ω : Type} [Field Ω] [Algebra R Ω]
    [Algebra (ResidueField W) Ω]
    (c : ∀ a : R, algebraMap (ResidueField W) Ω (residue W ⟨a, hR a.2⟩) = algebraMap R Ω a)
    (S : Set (OrderEmbOfFinCondition L W)) (s : Set L) (h : ∀ V ∈ S, ∀ x ∈ gen R s, x ∈ V.V) :
    ∃ Φ : Ω ⊗[R] gen R s →+ Ω ⊗[ResidueField W] ∀ V : S, V.1.AlgebraicClosureMvPolynomialCarrier, ∀ ω x, Φ (ω ⊗ₜ x) = ω ⊗ₜ fun V => V.1.polynomialIdentity x := by
  refine ⟨liftAddHom ((AddMonoidHom.compHom' (zMod_84 S _ h)).comp (LinearMap.toAddMonoidHom'.comp
    (TensorProduct.mk (ResidueField W) Ω _).toAddMonoidHom)) fun r ω x => ?_, fun ω x => rfl⟩
  change (r • ω) ⊗ₜ[ResidueField W] zMod_84 S _ h x = ω ⊗ₜ zMod_84 S _ h (r • x)
  rw [Algebra.smul_def r ω, ← c, ← Algebra.smul_def, smul_tmul]
  exact congrArg _ (funext fun V => (polynomialIdentityEqResidue V.1 ⟨r, hR r.2⟩ (h _ V.2 _ x.2)).symm)

variable [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L]

theorem evalDistinct_3 (h : PointRepContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ x : L} (hφ : Transcendental K φ)
    (hx : x ∈ subringInProof_23 W.toSubring φ) (h0 : ∀ V ∈ isReducedCompleteOrthogonal W φ, V.polynomialIdentity x = 0) :
    ∃ a : W, residue W a = 0 ∧ ∃ y ∈ subringInProof_23 W.toSubring φ, x = algebraMap K L a * y := by
  obtain ⟨fin, ne, -, -, c1, -⟩ := h.closure K L W hW _ hφ
  choose a ha using fun V => ((h.basic K L W hW).2.2.1 V).2.1 x
  obtain ⟨V, hV, hm⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) fin ne
  obtain ⟨h1, h2⟩ := (c1 x).1 hx
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨0, map_zero _, 0, zero_mem _, (mul_zero _).symm⟩
  have a0 : algebraMap K L (a V) ≠ 0 := fun e => x0 (by simpa [e] using ha V)
  have lt := (V.aevalAevalEqZero (h2 V hV)).1 (h0 V hV)
  rw [ha] at lt
  have mem := (V.V.valuation_le_one_iff _).1 lt.le
  refine ⟨⟨a V, (V.above _).1 mem⟩, ?_, algebraMap K L (a V)⁻¹ * x, (c1 _).2 ⟨mul_mem (algebraMapMemSubring_2 trivial) h1,
    fun V' hV' => ?_⟩, by rw [map_inv₀, mul_inv_cancel_left₀ a0]⟩
  · apply (algebraMap (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier).injective
    rw [← V.polynomialIdentityEqAlgebraMap, map_zero]
    exact (V.aevalAevalEqZero mem).2 lt
  · rw [← V'.V.valuation_le_one_iff, map_mul, ha, ← map_mul, ← map_mul, V'.V.valuation_le_one_iff, V'.above,
      ← W.valuation_le_one_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hm V' hV') zero_le

theorem valuationIdentity_23 (h : PointRepContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) {f x y : L} (hf : Transcendental K f)
    (hx : x ∈ subringInProof_23 W.toSubring f) (hy : y ∈ subringInProof_23 W.toSubring f⁻¹) (e : ∀ V ∈ isReducedCompleteOrthogonal W f, V.polynomialIdentity x = V.polynomialIdentity y) :
    ∃ c, ∀ V ∈ isReducedCompleteOrthogonal W f, V.polynomialIdentity x = algebraMap (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier c := by
  obtain ⟨-, ⟨V₀, h₀⟩, inv, -⟩ := h.closure K L W hW _ hf
  obtain ⟨_, _, hc, hb, -⟩ := h.basic K L W hW
  have key : ∀ U : ValuationSubring L, ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U ∧ ∃ z ∈ subringInProof_23 W.toSubring φ,
      ∀ V ∈ isReducedCompleteOrthogonal W f, z ∈ V.V ∧ V.polynomialIdentity z = V.polynomialIdentity x := fun U => (U.mem_or_inv_mem f).elim
    (fun m => ⟨f, by simp, m, x, hx, fun V hV => ⟨subringLeToSubring V.above hV.1 hx, rfl⟩⟩)
    fun m => ⟨f⁻¹, by simp, m, y, hy, fun V hV => ⟨subringLeToSubring V.above (inv.ge hV).1 hy, (e V hV).symm⟩⟩
  have const : ∀ V ∈ isReducedCompleteOrthogonal W f, ∃ c, algebraMap (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier c = V.polynomialIdentity x := fun V hV => by
    have := (hc V).1
    by_contra c
    have tr : Transcendental (ResidueField W) (V.polynomialIdentity x) := transcendentalIffRange.2 c
    obtain ⟨P, hP⟩ := existsHeightOneSpectrumAsIdeal (t := (V.polynomialIdentity x)⁻¹) (fun c => tr (IsAlgebraic.inv_iff.1 c)) 0
    obtain ⟨φ, -, m, z, hz, hz'⟩ := key (AnalyticOnNhdSubfieldCondition.ring ⟨V, P⟩)
    have le : P.1 (V.polynomialIdentity z) ≤ 1 := (((hb ⟨V, P⟩).2 z).2.1.1 (subringLeToSubring (hb _).1 m hz)).2
    rw [(hz' V hV).2] at le
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2
      fun e => c ⟨0, by rw [e, map_zero]⟩))] at hP
    exact hP.not_ge le
  obtain ⟨c, hc₀⟩ := const V₀ h₀
  obtain ⟨a, rfl⟩ := residue_surjective c
  have := h.connected K L W hW f hf {V ∈ isReducedCompleteOrthogonal W f | V.polynomialIdentity x = algebraMap (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier (residue W a)}
    (Set.sep_subset _ _) ⟨V₀, h₀, hc₀.symm⟩ fun b b' m m' l => ⟨m', ?_⟩
  · exact ⟨_, fun V hV => (this.ge hV).2⟩
  obtain ⟨φ, hφ, hMeasurableIdentity_2, z, hz, hz'⟩ := key b.ring
  obtain ⟨l1, -, -, -, -, -, -, l2Impl, -⟩ := h.contractInProof K L W hW f hf b.ring (hb b).1
  have r : ∀ V ∈ isReducedCompleteOrthogonal W f, V.polynomialIdentity (z - algebraMap K L a) = V.polynomialIdentity x - algebraMap (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier (residue W a) :=
    fun V hV => by rw [V.redIdentity (hz' V hV).1 ((V.above _).2 a.2), (hz' V hV).2, V.polynomialIdentityEqAlgebraMap]
  have := ((l2Impl _ (hb b').1).1 l (z - algebraMap K L a) ((l1 φ hφ hMeasurableIdentity_2 _).2 ⟨1, one_mem _, map_one _, by
    rw [one_mul]; exact sub_mem hz (algebraMapMemSubring_2 a.2)⟩)).2 (((hb b).2 _).2.2.2
      ⟨sub_mem (hz' _ m.1).1 ((b.1.above _).2 a.2), by rw [r _ m.1, m.2, sub_self, map_zero]; exact zero_lt_one⟩)
  have lt := (((hb b').2 _).2.2.1 this).2
  obtain ⟨c, hc'⟩ := const _ m'
  rw [r _ m'] at lt
  rw [← aEqB_14 b'.2 (a := c) (by rw [hc', sub_self, map_zero]; exact zero_lt_one) lt, hc']

end Arithmetic.FunctionFieldValuations.TensorProductTmulTheory
