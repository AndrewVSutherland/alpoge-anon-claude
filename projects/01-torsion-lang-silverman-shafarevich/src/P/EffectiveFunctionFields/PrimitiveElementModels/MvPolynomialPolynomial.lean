module
public import P.EffectiveFunctionFields.PrimitiveElementModels.LiftCondition3Cone
public import P.EffectiveFunctionFields.PrimitiveElementModels.ValuationConditionMvPolynomial
public import P.EffectiveFunctionFields.PrimitiveElementModels.RelHclosed
public import P.EffectiveFunctionFields.PrimitiveElementModels.Equations
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.CardConditionCondition

open MvPolynomial Arithmetic.V.EffectiveForm Fintype LiftCondition_3

section
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {X : L}

theorem aevalNeZero_64 (M : ModelInProof s ρ w θ u v X n) :
    aeval (formsImpl M.ℓ ρ θ u (encodeBound X w)) M.Δ ≠ 0 := by
  intro h
  apply M.ne_zero.2.2.1
  have h' : aeval (formsImpl M.ℓ ρ θ u (encodeBound X w)) (map (Int.castRingHom ℚ) M.Δ) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact h
  have h0 := M.indep.eq_zero_of_aeval_eq_zero _ h'
  exact map_injective _ Int.cast_injective (by rw [h0, map_zero])

theorem valueEqForms (M : ModelInProof s ρ w θ u v X n) : M.valueImpl ∘ M.base = formsImpl M.ℓ ρ θ u (encodeBound X w) := by
  funext j
  simp only [Function.comp_apply, ModelInProof.valueImpl, M.hBaseIdentity.1 j]
  exact mul_div_cancel_left₀ _ (aevalNeZero_64 M)

theorem aevalPolynomial (M : ModelInProof s ρ w θ u v X n) (i : ℕ) : aeval M.valueImpl (M.rel i) = 0 := by
  have hmem : map (Int.castRingHom ℚ) (M.rel i) ∈ RingHom.ker (aeval (R := ℚ) M.valueImpl) := by
    rw [show RingHom.ker (aeval (R := ℚ) M.valueImpl) = _ from M.relations]
    exact Ideal.subset_span ⟨i, rfl⟩
  rw [RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap] at hmem
  exact hmem

theorem isIntegralValue (M : ModelInProof s ρ w θ u v X n) (k : Fin M.N) :
    IsIntegral (EffectiveAlgebra.subalgebraInProof_16 (M.valueImpl ∘ M.base)) (M.valueImpl k) := by
  rw [valueEqForms]
  set t := formsImpl M.ℓ ρ θ u (encodeBound X w)
  let φ : MvPolynomial (Fin (n + 2)) ℤ →+* EffectiveAlgebra.subalgebraInProof_16 t :=
    (aeval fun j => (⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : EffectiveAlgebra.subalgebraInProof_16 t)).toRingHom
  refine ⟨(M.eqn k).map φ, (M.monic.2 k).map φ, ?_⟩
  have hφ : (algebraMap (EffectiveAlgebra.subalgebraInProof_16 t) L).comp φ = (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · simp [φ]
  rw [Polynomial.eval₂_map, hφ]
  exact M.hEqnMembership k

end

theorem boundedDegree_103 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

abbrev CardCarrier (N s n : ℕ) : Type :=
  Fin s ⊕ (Unit ⊕ {p : (B : Finset (Fin N)) × (B → Fin s) // p.1.card + (n + 2) = N})

def finsuppMembership {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) : CardCarrier N s n → MvPolynomial (Fin N) ℤ
  | .inl i => rel i
  | .inr (.inl _) => rename b Δ
  | .inr (.inr p) => adjugateEqPerm rel p.1.1 fun i => (p.1.2 i : ℕ)

def mvPolynomialPolynomial_4 {σ : Type} (r : MvPolynomial σ ℤ) (rel : ℕ → MvPolynomial σ ℤ) : ℕ → MvPolynomial σ ℤ
  | 0 => r
  | i + 1 => rel i

theorem cardEqCastRingHom {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (hrel : ∀ i, s ≤ i → rel i = 0) :
    Ideal.span ((Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∪ {map (Int.castRingHom ℚ) (rename b Δ)} ∪
      {p | ∃ (B : Finset (Fin N)) (e : B → ℕ), B.card + (n + 2) = N ∧ p = map (Int.castRingHom ℚ) (adjugateEqPerm rel B e)}) ≤
    EffectiveAlgebra.idealMvPolynomial_13 ℚ (finsuppMembership (s := s) rel b Δ) := by
  rw [Ideal.span_le]
  rintro p ((⟨i, rfl⟩ | rfl) | ⟨B, e, hB, rfl⟩)
  · by_cases hi : i < s
    · exact Ideal.subset_span ⟨.inl ⟨i, hi⟩, rfl⟩
    · show map _ (rel i) ∈ _
      rw [hrel i (not_lt.mp hi), map_zero]; exact zero_mem _
  · exact Ideal.subset_span ⟨.inr (.inl ()), rfl⟩
  · by_cases he : ∀ i, e i < s
    · exact Ideal.subset_span ⟨.inr (.inr ⟨⟨B, fun i => ⟨e i, he i⟩⟩, hB⟩), rfl⟩
    · push_neg at he
      obtain ⟨i, hi⟩ := he
      have h0 : adjugateEqPerm rel B e = 0 := Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [hrel _ hi]
      rw [h0, map_zero]; exact zero_mem _

theorem cardLePow_71 (N s n : ℕ) : card (CardCarrier N s n) ≤ s + 1 + 2 ^ N * (s + 1) ^ N := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  have h1 := Fintype.card_subtype_le (fun p : (B : Finset (Fin N)) × (B → Fin s) => p.1.card + (n + 2) = N)
  have h2 : card ((B : Finset (Fin N)) × (B → Fin s)) ≤ 2 ^ N * (s + 1) ^ N := by
    rw [Fintype.card_sigma]
    calc ∑ B : Finset (Fin N), card (B → Fin s) ≤ ∑ _B : Finset (Fin N), (s + 1) ^ N := by
          refine Finset.sum_le_sum fun B _ => ?_
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
          calc s ^ B.card ≤ (s + 1) ^ B.card := Nat.pow_le_pow_left (Nat.le_succ s) _
            _ ≤ (s + 1) ^ N := Nat.pow_le_pow_right (Nat.succ_pos s) (by simpa using B.card_le_univ)
      _ = 2 ^ N * (s + 1) ^ N := by simp [Finset.card_univ, Fintype.card_finset]
  omega

theorem boundedDegreeFinsuppMembership {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (hN : N ≤ s) (hrel : ∀ i, Bounded s (rel i)) (hΔ : Bounded s Δ)
    (j : CardCarrier N s n) : Bounded (s * (3 * s)) (finsuppMembership rel b Δ j) := by
  have hs : s ≤ s * (3 * s) := by rcases Nat.eq_zero_or_pos s with h | h <;> [simp [h]; nlinarith]
  rcases j with i | _ | ⟨⟨B, e⟩, hB⟩
  · exact boundedDegree_103 hs (hrel i)
  · exact boundedDegree_103 hs ((boundedDegree_2 (Fin (n + 2)) (Fin N) s s Δ 0).2.2.2.2.2.2.2.2.2.1 hΔ b)
  · have hNormLeX : ∀ i j : B, Bounded (2 * s) (pderiv (j : Fin N) (rel (e i : ℕ))) := fun i j =>
      (boundedDegree_2 (Fin N) (Fin N) s s (rel (e i : ℕ)) 0).2.2.2.2.2.2.2.2.1 (hrel _) j
    have hdetImpl := (boundedDegree_2 (Fin N) B (2 * s) (2 * s) 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (Matrix.of fun i j : B => pderiv (j : Fin N) (rel (e i : ℕ))) fun i j => hNormLeX i j
    have hB' : card B ≤ s := (Fintype.card_coe B ▸ B.card_le_univ.trans (by simpa using hN))
    refine boundedDegree_103 ?_ hdetImpl
    calc card B * (2 * s + card B) ≤ s * (2 * s + s) := Nat.mul_le_mul hB' (by omega)
      _ = s * (3 * s) := by ring

theorem cardLePow {G : ℕ → ℕ} (hG : ValuationCondition G) (s : ℕ) :
    s + s + 1 + (s + 1 + 2 ^ s * (s + 1) ^ s) ≤ G^[6] s ∧ s * (3 * s) ≤ G^[6] s := by
  have h0 : s ≤ G^[0] s := le_rfl
  have hs1 : s + 1 ≤ G^[1] s := hG.addLeMax 1 s
  have hs : s ≤ G^[1] s := hG.bLePow 1 s
  have hp : (s + 1) ^ s ≤ G^[2] s := hG.derivIdealSheafIterate_pow_le hs1 hs
  have h2 : 2 ^ s ≤ G^[2] s := hG.up (hG.powLeExp h0) (by norm_num)
  have hm : 2 ^ s * (s + 1) ^ s ≤ G^[3] s := hG.mulLeMax h2 hp
  have hEquivIdentity : s + 1 ≤ G^[3] s := hG.up hs1 (by norm_num)
  have ha : s + 1 + 2 ^ s * (s + 1) ^ s ≤ G^[4] s := hG.add_memInProof hEquivIdentity hm
  have hss : s + s + 1 ≤ s + 1 + 2 ^ s * (s + 1) ^ s := by
    have h3 := Nat.lt_two_pow_self (n := s)
    have h4 : 1 ≤ (s + 1) ^ s := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hss' : s + s ≤ G^[1] s := hG.add_memInProof h0 h0
  have h3s : s + s + s ≤ G^[2] s := hG.add_memInProof hss' hs
  refine ⟨hG.up (hG.add_memInProof (hss.trans ha) ha) (by norm_num), hG.up ?_ (by norm_num : 3 ≤ 6)⟩
  calc s * (3 * s) = s * (s + s + s) := by ring
    _ ≤ G^[3] s := hG.mulLeMax (hG.up hs (by norm_num)) h3s

theorem sizeValue_2 (hE : CharZeroRelCondition_2) (hS : ValuationConditionMvPolynomial) : CardConditionCondition := by
  intro hminImpl G hG hGGIndepHspanHsize s ρ n ι α β γ K L _ _ _ _ _ _ w θ u v X M hΔ
  obtain ⟨hn, -, hSize_8, -, -, -, hNsImpl, -, hSize_6, hrel0⟩ := M.size
  obtain ⟨r₀, hr₀, isIrreducibleOfMemIntersection⟩ := hE hminImpl L M.N n M.valueImpl M.base M.rel M.Δ
    (by rw [valueEqForms]; exact M.indep) (isIntegralValue M) M.closed M.relations hΔ
  have heightLeFinrank := cardLePow hG s
  have hcard : M.N + (n + 1) + card (CardCarrier M.N s n) ≤ G^[6] s := by
    have hc := cardLePow_71 M.N s n
    have hpowImpl : 2 ^ M.N * (s + 1) ^ M.N ≤ 2 ^ s * (s + 1) ^ s :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hNsImpl) (Nat.pow_le_pow_right (by omega) hNsImpl)
    have := heightLeFinrank.1
    omega
  have hbdd : ∀ j, Bounded (G^[6] s) (finsuppMembership (s := s) M.rel M.base M.Δ j) :=
    fun j => boundedDegree_103 heightLeFinrank.2 (boundedDegreeFinsuppMembership _ _ _ hNsImpl hSize_6 hSize_8 j)
  obtain ⟨res, hResultantIdentity, valuationSubringInProof_121, hResCardCarrier⟩ := hS G hG hGGIndepHspanHsize.2.1 (G^[6] s) M.N (n + 1) (CardCarrier M.N s n)
    (finsuppMembership (s := s) M.rel M.base M.Δ) (M.base ∘ Fin.succ) hcard hbdd
    ⟨r₀, hr₀, cardEqCastRingHom M.rel M.base M.Δ hrel0 isIrreducibleOfMemIntersection⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hResCardCarrier
  set hMulIdentity_186 := rename (M.base ∘ Fin.succ) res -
    ∑ j : Unit ⊕ {p : (B : Finset (Fin M.N)) × (B → Fin s) // p.1.card + (n + 2) = M.N},
      c (.inr j) * finsuppMembership (s := s) M.rel M.base M.Δ (.inr j) with inrFinsuppMembership_3
  have h0 : hMulIdentity_186 = ∑ i : Fin s, c (.inl i) * M.rel i := by
    rw [inrFinsuppMembership_3, ← hc, Fintype.sum_sum_type, add_sub_cancel_right]
    rfl
  refine ⟨{ res := res, rel := mvPolynomialPolynomial_4 hMulIdentity_186 M.rel, size := ?_, ne_zero := hResultantIdentity, evalEqZero_6 := ?_, smooth := ?_ }⟩
  · refine boundedDegree_103 ?_ valuationSubringInProof_121
    rw [← Function.iterate_add_apply]
    exact hG.powLeSize (by norm_num) le_rfl
  · rintro (_ | i)
    · simp [mvPolynomialPolynomial_4, h0, aevalPolynomial]
    · exact aevalPolynomial M i
  · intro k _ z hz integerInProof_26 relInProof_23
    have hz0Impl : aeval z hMulIdentity_186 = 0 := hz 0
    rw [inrFinsuppMembership_3, map_sub, Fintype.sum_sum_type, Fintype.sum_unique, map_add, sub_add_eq_sub_sub] at hz0Impl
    have hValueNeZero_15 : aeval z (c (.inr (.inl default)) * finsuppMembership (s := s) M.rel M.base M.Δ (.inr (.inl default))) = 0 := by
      rw [map_mul]
      simp only [finsuppMembership, aeval_rename]
      rw [integerInProof_26, mul_zero]
    rw [hValueNeZero_15, sub_zero, sub_eq_zero, aeval_rename] at hz0Impl
    rw [hz0Impl] at relInProof_23
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa using relInProof_23)
    have hm := right_ne_zero_of_mul hp
    refine ⟨p.1.1, fun i => (p.1.2 i : ℕ) + 1, by rw [Fintype.card_fin]; exact p.2, ?_⟩
    have hdetImpl : (Matrix.of fun i j : p.1.1 => aeval z (pderiv (j : Fin M.N)
        (mvPolynomialPolynomial_4 hMulIdentity_186 M.rel ((p.1.2 i : ℕ) + 1)))).det = aeval z (adjugateEqPerm M.rel p.1.1 fun i => (p.1.2 i : ℕ)) := by
      rw [adjugateEqPerm, AlgHom.map_det]; rfl
    rw [hdetImpl]; exact hm

end Arithmetic.AbelianHeights.ThetaNullHeight.CardConditionCondition

namespace Arithmetic.AbelianHeights.ThetaNullHeight

public theorem sizeValue : LiftCondition_3.CardConditionCondition :=
  CardConditionCondition.sizeValue_2 CardConditionCondition.ConsZeroEqSingleZeroSInfMinimalTheory.relHclosed_2
    CardConditionCondition.HidentIsIntegerTheory.linHcard

end Arithmetic.AbelianHeights.ThetaNullHeight
