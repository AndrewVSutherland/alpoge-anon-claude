import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

namespace Arithmetic.FunctionFieldValuations
namespace DivRightCommInvLtOneTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} (V : OrderEmbOfFinCondition L W) (D : Derivation K L L)

theorem mvPolynomialIdentity (hvImpl : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) {v : L} (v0 : v ≠ 0) :
    ∃ (a : K) (u : L), a ≠ 0 ∧ V.V.valuation u = 1 ∧ v = algebraMap K L a * u := by
  obtain ⟨a, ha⟩ := hvImpl v
  have a0 : algebraMap K L a ≠ 0 := fun e => v0 (by simpa [e] using ha)
  exact ⟨a, v / algebraMap K L a, by simpa using a0, by rw [map_div₀, ha, div_self (by simpa using a0)],
    (mul_div_cancel₀ _ a0).symm⟩

theorem algebraMapIdentity_150 (a : K) (u : L) : D (algebraMap K L a * u) = algebraMap K L a * D u := by
  rw [← Algebra.smul_def, ← Algebra.smul_def, D.map_smul]

theorem sizeBound (hvImpl : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) (hD : ∀ y ∈ V.V, D y ∈ V.V) :
    ∃ δ : Derivation (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier V.AlgebraicClosureMvPolynomialCarrier, ∀ y ∈ V.V, V.polynomialIdentity (D y) = δ (V.polynomialIdentity y) := by
  have z : ∀ y ∈ V.V, V.polynomialIdentity y = 0 → V.polynomialIdentity (D y) = 0 := fun y hy e => by
    rcases eq_or_ne y 0 with rfl | y0Impl
    · rw [map_zero, V.polynomialIdentityEqZero]
    obtain ⟨a, u, -, hu, rfl⟩ := mvPolynomialIdentity V hvImpl y0Impl
    rw [V.aevalAevalEqZero hy, map_mul, hu, mul_one] at e
    rw [V.aevalAevalEqZero (hD _ hy), algebraMapIdentity_150, map_mul]
    exact mul_lt_one_of_lt_of_le e ((V.V.valuation_le_one_iff _).2 (hD _ ((V.V.valuation_le_one_iff _).1 hu.le)))
  choose l matrixIdentity_5 hl using V.yIdentity_7
  have key : ∀ y ∈ V.V, V.polynomialIdentity (D (l (V.polynomialIdentity y))) = V.polynomialIdentity (D y) := fun y hy => by
    rw [← sub_eq_zero, ← V.redIdentity (hD _ (matrixIdentity_5 _)) (hD _ hy), ← map_sub]
    exact z _ (sub_mem (matrixIdentity_5 _) hy) (by rw [V.redIdentity (matrixIdentity_5 _) hy, hl, sub_self])
  refine ⟨.mk' { toFun z := V.polynomialIdentity (D (l z)), map_add' a b := ?_, map_smul' c a := ?_ } fun a b => ?_,
    fun y hy => (key y hy).symm⟩
  · rw [← V.polynomialIdentityIdentity_2 (hD _ (matrixIdentity_5 _)) (hD _ (matrixIdentity_5 _)), ← map_add, ← key _ (add_mem (matrixIdentity_5 a) (matrixIdentity_5 b)), V.polynomialIdentityIdentity_2 (matrixIdentity_5 a) (matrixIdentity_5 b),
      hl, hl]
  · obtain ⟨c, rfl⟩ := residue_surjective c
    have m := (V.above c).2 c.2
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, ← V.polynomialIdentityEqAlgebraMap, ← V.polynomialIdentityIdentity m (hD _ (matrixIdentity_5 _)), ← algebraMapIdentity_150,
      ← key _ (mul_mem m (matrixIdentity_5 a)), V.polynomialIdentityIdentity m (matrixIdentity_5 a), hl]
  · have := key _ (mul_mem (matrixIdentity_5 a) (matrixIdentity_5 b))
    rw [V.polynomialIdentityIdentity (matrixIdentity_5 a) (matrixIdentity_5 b), hl, hl, D.leibniz, smul_eq_mul, smul_eq_mul,
      V.polynomialIdentityIdentity_2 (mul_mem (matrixIdentity_5 a) (hD _ (matrixIdentity_5 b))) (mul_mem (matrixIdentity_5 b) (hD _ (matrixIdentity_5 a))), V.polynomialIdentityIdentity (matrixIdentity_5 a) (hD _ (matrixIdentity_5 b)),
      V.polynomialIdentityIdentity (matrixIdentity_5 b) (hD _ (matrixIdentity_5 a)), hl, hl] at this
    exact this

theorem adjoinRootMaximalIdeal {s y : L} (hs : V.V.valuation s = 1) (hy : y ∈ V.V) (h₁ : D s ∈ V.V) (h₂ : D (s * y) ∈ V.V) :
    D y ∈ V.V := by
  have := sub_mem h₂ (mul_mem hy h₁)
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_right, ← V.V.valuation_le_one_iff, map_mul, hs,
    one_mul] at this
  exact (V.V.valuation_le_one_iff _).1 this

theorem mvPolynomialDistinct (hvImpl : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) {x : L}
    (hp : ∀ p : K[X], aeval x p ∈ V.V ↔ ∀ n, p.coeff n ∈ W) (hx : D x ∈ V.V) {r : L} (hr : r ∈ K⟮x⟯) (m : r ∈ V.V) :
    D r ∈ V.V := by
  have poly : ∀ p : K[X], aeval x p ∈ V.V → D (aeval x p) ∈ V.V := fun p h => by
    rw [D.map_aeval, smul_eq_mul]
    refine mul_mem ((hp _).2 fun n => ?_) hx
    rw [coeff_derivative]
    exact mul_mem ((hp p).1 h _) (add_mem (natCast_mem W n) (one_mem W))
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff K r).1 hr
  rcases eq_or_ne (aeval x q) 0 with q0 | q0
  · simp [q0]
  obtain ⟨a, u, a0, hu, e⟩ := mvPolynomialIdentity V hvImpl q0
  have hRootIdentity : algebraMap K L a ≠ 0 := by simpa using a0
  have mu := (V.V.valuation_le_one_iff _).1 hu.le
  have e₁ : u = aeval x (C a⁻¹ * q) := by rw [map_mul, aeval_C, e, map_inv₀, inv_mul_cancel_left₀ hRootIdentity]
  have e₂ : u * (aeval x p / aeval x q) = aeval x (C a⁻¹ * p) := by
    rw [e₁, map_mul, map_mul, mul_assoc, mul_div_cancel₀ _ q0]
  exact adjoinRootMaximalIdeal V D hu m (e₁ ▸ poly _ (e₁ ▸ mu)) (e₂ ▸ poly _ (e₂ ▸ mul_mem mu m))

variable [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L] (h : LatticeContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) {x : L}
  (hx : MatrixAlgCondition K V.V x)
include h hW hx

theorem fderivBound : ∃ s : Finset L, (∀ y ∈ s, y ∈ V.V) ∧ ∀ D : Derivation K L L, D x ∈ V.V → (∀ y ∈ s, D y ∈ V.V) →
    ∀ y ∈ V.V, D y ∈ V.V := by
  classical
  obtain ⟨-, hvImpl, -, hp⟩ := (h.basic K L W hW).2.2.1 V
  obtain ⟨t, hp⟩ := hp x hx
  obtain ⟨-, -, -, -, cl, -, -, den, -⟩ := h.closure K L W hW x t
  obtain ⟨β, -, -, m, -, -, hβ⟩ := (h.frame K L W hW x t).2.2
  have depInProof_7 : ∀ a, β a ∈ V.V := fun a => ((cl _).1 (m a)).2 V hx
  refine ⟨Finset.univ.image β, by simpa using depInProof_7, fun D derivationRatFunc_2 dbImpl y hy => ?_⟩
  have : ∀ z ∈ subringInProof_23 W.toSubring x, D z ∈ V.V := fun z hz => by
    rw [← β.sum_repr z, map_sum]
    refine sum_mem fun a _ => ?_
    have r := hβ z ((cl z).1 hz).2 a V hx
    rw [IntermediateField.smul_def, smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem r (dbImpl _ (by simp))) (mul_mem (depInProof_7 a) (mvPolynomialDistinct V D hvImpl hp derivationRatFunc_2 (β.repr z a).2 r))
  obtain ⟨s, ms, hs, e⟩ := den V hx y hy
  exact adjoinRootMaximalIdeal V D hs hy (this _ ms) (this _ e)

theorem comapBound (hD : D x = 1) : ∀ y ∈ V.V, D y ∈ V.V := by
  obtain ⟨s, m, hs⟩ := fderivBound V h hW hx
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨_, hvImpl, mv, -⟩ := hV V
  refine hs D (hD ▸ one_mem _) fun y hy => by_contra fun n => ?_
  obtain ⟨z, hz, top⟩ := s.exists_max_image (fun z => V.V.valuation (D z)) ⟨y, hy⟩
  rw [← V.V.valuation_le_one_iff, not_le] at n
  have factorialBound := n.trans_le (top y hy)
  have pos := zero_lt_one.trans factorialBound
  have z0 : D z ≠ 0 := by simpa using pos.ne'
  have e : ∀ w, ((D z)⁻¹ • D) w = (D z)⁻¹ * D w := fun _ => rfl
  have small : V.V.valuation (((D z)⁻¹ • D) x) < 1 := by rwa [e, hD, mul_one, map_inv₀, inv_lt_one₀ pos]
  have valuationBound := (V.V.valuation_le_one_iff _).1 small.le
  obtain ⟨δ, hδ⟩ := sizeBound V ((D z)⁻¹ • D) hvImpl (hs _ valuationBound fun w hw => by
    rw [← V.V.valuation_le_one_iff, e, map_mul, map_inv₀, inv_mul_le_one₀ pos]; exact top w hw)
  have := finiteDimensionalInProof ((mv x).1 hx)
  have d0 := dEqZero_3 inferInstance δ ((hδ x hx.1).symm.trans ((V.aevalAevalEqZero valuationBound).2 small))
  have := hδ z (m z hz)
  rw [d0, e, inv_mul_cancel₀ z0, V.redEqOne] at this
  exact one_ne_zero this

end DivRightCommInvLtOneTheory
open DivRightCommInvLtOneTheory AlgebraicFunctionFields.V

theorem basicDivEqInvMul (h : LatticeContractData) : IntermediateFieldAdjoinCondition_3 := by
  intro K L _ _ _ _ _ _ W hW d d0 V x hx
  obtain ⟨-, hvImpl, -, hp⟩ := (h.basic K L W hW).2.2.1 V
  have x0 := evalNeZero_4 d0 (hp x hx).1
  have e : ∀ w, ((d x)⁻¹ • d) w = d w / d x := fun _ => (div_eq_inv_mul _ _).symm
  have k := comapBound V ((d x)⁻¹ • d) h hW hx (by rw [e, div_self x0])
  obtain ⟨δ, hδ⟩ := sizeBound V _ hvImpl k
  simp only [e] at k hδ
  refine ⟨x0, fun v => ?_, δ, by rw [← hδ x hx.1, div_self x0, V.redEqOne], fun y hy => ⟨k y hy, hδ y hy⟩⟩
  rcases eq_or_ne v 0 with rfl | v0
  · simp
  obtain ⟨a, u, a0, hu, rfl⟩ := mvPolynomialIdentity V hvImpl v0
  rw [algebraMapIdentity_150, mul_div_mul_left _ _ (by simpa using a0), div_right_comm, ← V.V.valuation_le_one_iff, map_div₀, hu,
    div_one, V.V.valuation_le_one_iff]
  exact k _ ((V.V.valuation_le_one_iff _).1 hu.le)

end Arithmetic.FunctionFieldValuations
