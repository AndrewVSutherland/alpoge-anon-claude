import P.FunctionFieldValuations.GaussValuationExtensions.ExistsCard
import P.FunctionFieldValuations.GaussValuationExtensions.FinrankLeCard

namespace Arithmetic.FunctionFieldValuations
open AlgebraicFunctionFields.V IsLocalRing IntermediateField Module
open scoped Classical

namespace BasicCastAddOneTheory
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {x : L}

noncomputable def triv (W : ValuationSubring K) (f : L) : SubringResidueFieldUnitData W f where
  t _ := 1
  D := 0
  E _ := 0
  unit _ _ := map_one _
  specIdentity Q := by simp [valuationSubringInProof.valuationIdentity]
  closed b _ := by simp [valuationSubringInProof.valuationIdentity, OrderEmbOfFinCondition.redEqOne]

variable [IsAlgClosed K] [submoduleInProof_4 K L] [CharZero K] (h : JoinContractData) (hq : ∀ q : ℚ, (q : K) ∈ W)
include h hq

theorem flatLeCard (hx : Transcendental K x) (T : Finset K) (hT : 1 < T.card) :
    ∃ (f : L) (S : Finset (AnalyticOnNhdSubfieldCondition L W)), Transcendental K f ∧
      (∀ b, b ∈ S ↔ b.1 ∈ isReducedCompleteOrthogonal W f ∧ ¬ Flat x T b.ring.toSubring) ∧
      (∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → Flat x T b.ring.toSubring → Flat x T (b.detLog f)) ∧
      (finrank K⟮x⟯ L : ℤ) * (T.card - 1) ≤ ∑ᶠ V ∈ isReducedCompleteOrthogonal W f, (2 * V.g - 2) + S.card := by
  obtain ⟨C, a, c1, c2, c3Impl, ofNatCond, ofNatCond_2⟩ := existsCard_2 (fun c c' : K => W.valuation (c - c')) T (Finset.card_pos.1 (by omega))
  let z : K → L := fun c => natDegreeNeEval x (a c) (c - a c)
  have ne : ∀ c ∈ C, c - a c ≠ 0 := fun c hc => sub_ne_zero.2 (c3Impl c hc).2.symm
  have tendstoGtAtTop_2 : ∀ c ∈ C, Transcendental K (z c) := fun c hc => transcendentalInProof_30 hx (ne c hc)
  obtain ⟨f, hf, j1Impl, j2Impl⟩ := h.join K L W hq (C.image z) (.image (Finset.card_pos.1 (by omega)) _)
    (Finset.forall_mem_image.2 tendstoGtAtTop_2)
  have j : ∀ V, V ∈ isReducedCompleteOrthogonal W f ↔ ∃ c ∈ C, MatrixAlgCondition K V.V (z c) := fun V => by
    rw [j1Impl]; simp [isReducedCompleteOrthogonal]
  have fin := (h.closure K L W hq f hf).1
  choose S hS using flatIff_2 h hq hx T
  refine ⟨f, fin.toFinset.sigma S, hf, fun b => ?_, fun b hb => ?_, ?_⟩
  · rw [Finset.mem_sigma, fin.mem_toFinset, hS]
  · obtain ⟨c, hc, m⟩ := (j _).1 hb
    exact flatDetLog h hq hf b (c3Impl c hc).1 m (j2Impl _ ((h.basic K L W hq).2.2.2.1 b).1 _ (Finset.mem_image_of_mem z hc))
  have e1 : ∀ c ∈ C, (finrank K⟮x⟯ L : ℤ) = ∑ V ∈ fin.toFinset with MatrixAlgCondition K V.V (z c),
      (finrank (ResidueField W)⟮V.polynomialIdentity (z c)⟯ V.AlgebraicClosureMvPolynomialCarrier : ℤ) := fun c hc => by
    have s : isReducedCompleteOrthogonal W (z c) = ↑(fin.toFinset.filter fun V => MatrixAlgCondition K V.V (z c)) := Set.ext fun V => by
      rw [Finset.mem_coe, Finset.mem_filter, fin.mem_toFinset, j]
      exact ⟨fun m => ⟨⟨c, hc, m⟩, m⟩, fun m => m.2⟩
    rw [← leAntisymmAdjoinSimpleLeIffEq (a := a c) (ne c hc), ← (h.frame K L W hq _ (tendstoGtAtTop_2 c hc)).1, s, finsum_mem_coe_finset,
      Nat.cast_sum]
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, Finset.card_sigma, Nat.cast_sum, ← Finset.sum_add_distrib, ← c2,
    Nat.cast_add_one, add_sub_cancel_right, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_congr rfl e1]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun V hV => ?_
  rw [← Finset.sum_filter]
  obtain ⟨c, hc⟩ := (j V).1 (fin.mem_toFinset.1 hV)
  have sub := Finset.filter_subset (fun c => MatrixAlgCondition K V.V (z c)) C
  obtain ⟨c₀, d1, d2, d3⟩ := ofNatCond_2 _ sub ⟨c, Finset.mem_filter.2 hc⟩
  exact finrankLeCard h hq V a _ (fun c hc => ⟨c1 (sub hc), (c3Impl c (sub hc)).1⟩) (fun c hc => (Finset.mem_filter.1 hc).2)
    (fun c hc c' hc' => ofNatCond c (sub hc) c' (sub hc')) d1 d2 d3 (S V) fun P => (hS V P).2

end BasicCastAddOneTheory
open BasicCastAddOneTheory

theorem submoduleUniv_5 (h : JoinContractData) : ValuationSubringInjectiveCondition := by
  intro K L _ _ _ _ _ _ W hq m Q hQ
  obtain ⟨x, hx, -⟩ := submoduleInProof_4.ex (k := K) (F := L)
  obtain ⟨T₀, H⟩ := h.comapDistinctLeAevalIdentity K L x hx
  let T : Finset K := {0, 1} ∪ T₀ ∪ Finset.univ.image fun j => (Q j).ev x
  have hT : 1 < T.card := Finset.one_lt_card.2 ⟨0, by simp [T], 1, by simp [T], zero_ne_one⟩
  obtain ⟨A, hA⟩ := polynomialEqIdeal hx T
  have FixMemMvPolynomialSymplecticGroup : ∀ j, Q j ∈ A := fun j => (hA _).2 (.inr (by simp [T]))
  obtain ⟨f, S, hf, s1, s2, s3Impl⟩ := flatLeCard h hq hx T hT
  rw [(H T A hA).2 fun t ht => by simp [T, ht]] at s3Impl
  have s4Impl := h.modelCondition K L W hq f hf (triv W f) S fun b hb => ((s1 b).1 hb).1
  have fin := (h.closure K L W hq f hf).1
  have e : ∑ᶠ V ∈ isReducedCompleteOrthogonal W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ isReducedCompleteOrthogonal W f, (V.g - 1) := by
    simp only [finsum_mem_eq_finite_toFinset_sum _ fin, Finset.mul_sum, mul_sub, mul_one]
  simp only [triv, map_zero, finsum_zero, zero_add] at s4Impl
  have up : ∀ U, HermiteCondition W U → ¬ Flat x T U.toSubring → ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → b.detLog f = detLog W f U →
      b ∈ S := fun U hU n b b1Impl b2Impl =>
    (s1 b).2 ⟨b1Impl, fun c => n (Flat.mono (h.contractInProof K L W hq f hf U hU).2.2.1 (b2Impl ▸ s2 b b1Impl c))⟩
  obtain ⟨-, -, -, B1Impl, B2Impl⟩ := h.basic K L W hq
  have a1 : ∀ P ∈ A, ∃ b ∈ S, b.detLog f = detLog W f (bijectiveKer W P) := fun P hP => by
    obtain ⟨b, b1Impl, b2Impl⟩ := (h.contractInProof_2 K L W hq f hf _ (B2Impl P).1 ((B2Impl P).2 f).1).1
    exact ⟨b, up _ (B2Impl P).1 (notFlatBijectiveKer h hq (Finset.card_pos.1 (by omega)) P ((hA P).1 hP)) b b1Impl b2Impl, b2Impl⟩
  obtain ⟨inj, N, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := injOnDistinct S A (fun b => b.detLog f) (fun P => detLog W f (bijectiveKer W P)) a1 (fun b hb => by
    have n := ((s1 b).1 hb).2
    exact by_contra fun c => n (flatToSubring h hq hx hf b
      (fun b' b1Impl b2Impl => by_contra fun d => c (.inl ⟨b', up _ (B1Impl b).1 n b' b1Impl b2Impl, d, b2Impl⟩))
      fun P p1 p2 => c (.inr ⟨P, (hA P).2 p2, p1⟩))) (by omega)
  choose μ m1 prodEqMul using fun j => a1 _ (FixMemMvPolynomialSymplecticGroup j)
  exact ⟨f, ⟨⟨N, μ, hf, fun b hb => ((s1 b).1 (n1 hb)).1, fun j => ((s1 _).1 (m1 j)).1, toNNRealSubmodule,
    fun j c => powBoundInProof_3 _ c _ (FixMemMvPolynomialSymplecticGroup j) (prodEqMul j).symm,
    fun j j' c => hQ (inj (FixMemMvPolynomialSymplecticGroup j) (FixMemMvPolynomialSymplecticGroup j') ((prodEqMul j).symm.trans (c ▸ prodEqMul j'))), prodEqMul, by omega⟩⟩⟩

end Arithmetic.FunctionFieldValuations
