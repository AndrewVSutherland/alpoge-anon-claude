import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.NormEqOne
import P.ClassFieldTheory.ArtinReciprocity.QuotientCarrier
import P.ClassFieldTheory.ArtinReciprocity.IdealEqOne
import P.ClassFieldTheory.ArtinReciprocity.UnitsValPowEqPowValEq

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem mulIdentity_1519 (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    (a b : Gal(L/K)) : a * b = b * a :=
  hψ (by rw [map_mul, map_mul, mul_comm])

private theorem pNeBot_3 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) : p ≠ ⊥ := by
  rintro rfl
  exact RingOfIntegers.not_isField K (Ring.isField_iff_maximal_bot.mpr hp)

private theorem existsGal_2 (ψ : Gal(L/K) →* ℂˣ) (I : Ideal (𝓞 K)) :
    ∃ g : Gal(L/K), uniqueFactorizationMonoidInProof_2 K L ψ I = ψ g := by
  unfold uniqueFactorizationMonoidInProof_2
  generalize UniqueFactorizationMonoid.normalizedFactors I = s
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | cons a s ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨valuationBound_3 K L a * g, by rw [Multiset.map_cons, Multiset.prod_cons, hg, map_mul, Units.val_mul]⟩

private theorem iNeIsCoprime_2 (ψ : Gal(L/K) →* ℂˣ) (m : Ideal (𝓞 K)) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I m ∧ uniqueFactorizationMonoidInProof_2 K L ψ I = ψ 1 :=
  ⟨⊤, top_ne_bot, (AlgebraMapCondition_5.idealNeIsCoprime m).2, by rw [topEqOne, map_one, Units.val_one]⟩

private theorem iNeIsCoprime (ψ : Gal(L/K) →* ℂˣ) (m : Ideal (𝓞 K))
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ IdealIsMaximalCondition K L p ∧ IsCoprime p m ∧ valuationBound_3 K L p = g} = ⊤) (g : Gal(L/K)) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I m ∧ uniqueFactorizationMonoidInProof_2 K L ψ I = ψ g := by
  have hg : g ∈ Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ IdealIsMaximalCondition K L p ∧ IsCoprime p m ∧ valuationBound_3 K L p = g} := hsurj ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p, hp, -, hpmImpl, rfl⟩ := hx
    exact ⟨p, pNeBot_3 p hp, hpmImpl,
      valuationBoundIdentity_6 ψ hp (pNeBot_3 p hp)⟩
  | one => exact iNeIsCoprime_2 ψ m
  | mul x y _ _ hx hy =>
    obtain ⟨I, hI0, hIm, hI⟩ := hx
    obtain ⟨J, hJ0Impl, hJLeIsLocalRing, hJImpl⟩ := hy
    obtain ⟨h0, hc⟩ := AlgebraMapCondition_5.mulNeIsCoprime ⟨hI0, hIm⟩ ⟨hJ0Impl, hJLeIsLocalRing⟩
    exact ⟨I * J, h0, hc, by rw [mulIdentity_87 ψ hI0 hJ0Impl, hI, hJImpl, map_mul, Units.val_mul]⟩
  | inv x _ hx =>
    obtain ⟨I, hI0, hIm, hI⟩ := hx
    have hpowImpl : ∀ n : ℕ, ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ IsCoprime J m ∧
        uniqueFactorizationMonoidInProof_2 K L ψ J = ψ (x ^ n) := by
      intro n
      induction n with
      | zero => rw [pow_zero]; exact iNeIsCoprime_2 ψ m
      | succ n ihn =>
        obtain ⟨J, hJ0Impl, hJLeIsLocalRing, hJImpl⟩ := ihn
        obtain ⟨h0, hc⟩ := AlgebraMapCondition_5.mulNeIsCoprime ⟨hJ0Impl, hJLeIsLocalRing⟩ ⟨hI0, hIm⟩
        exact ⟨J * I, h0, hc, by
          rw [mulIdentity_87 ψ hJ0Impl hI0, hJImpl, hI, pow_succ, map_mul, Units.val_mul]⟩
    have hinv : x⁻¹ = x ^ (orderOf x - 1) :=
      inv_eq_of_mul_eq_one_left (by rw [pow_sub_one_mul (orderOf_pos x).ne', pow_orderOf_eq_one])
    rw [hinv]
    exact hpowImpl _

private theorem cardEqFinrank_16 (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    Nat.card (Set.range fun g : Gal(L/K) => (ψ g : ℂ)) = Module.finrank K L := by
  rw [← Nat.card_congr (Equiv.ofInjective (fun g : Gal(L/K) => (ψ g : ℂ))
      (Units.val_injective.comp hψ))]
  convert IsGalois.card_aut_eq_finrank K L using 1

private theorem quotientCarrier_11 (m : Ideal (𝓞 K)) (hidx : cardQuotInProof K L m = Module.finrank K L) :
    Finite (AlgebraMapCondition_5.QuotientCarrier K L m) := by
  apply Nat.finite_of_card_ne_zero
  rw [AlgebraMapCondition_5.cardIdentity_23, hidx]
  exact Module.finrank_pos.ne'


theorem isCoprimeIffTop_3 (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (idealInProof_71 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K L p → m ≤ p)
    (hidx : cardQuotInProof K L m = Module.finrank K L)
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ IdealIsMaximalCondition K L p ∧ IsCoprime p m ∧ valuationBound_3 K L p = g} = ⊤)
    (h : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → IdealIsCoprimeCondition K L m I ⊤ →
      uniqueFactorizationMonoidInProof_2 K L ψ I = 1) :
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      (uniqueFactorizationMonoidInProof_2 K L ψ I = 1 ↔ IdealIsCoprimeCondition K L m I ⊤) := by
  classical
  intro I hI0 hIm
  have := quotientCarrier_11 m hidx
  have hab : ∀ a b : Gal(L/K), a * b = b * a := mulIdentity_1519 ψ hψ
  have hspanImpl : ∀ a : 𝓞 K, EmbeddingOfIsRealCondition K L m a → uniqueFactorizationMonoidInProof_2 K L ψ (Ideal.span {a}) = 1 := by
    intro a ha
    have h0 : Ideal.span {a} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
    refine h _ h0 (AlgebraMapCondition_5.idealNeIsCoprime_2 ha.1 ha.2.1).2
      ⟨1, a, ⊤, ⊤, AlgebraMapCondition_5.oneNeZeroInProof_4 m, ha, top_ne_bot, top_ne_bot, ?_, ?_, ?_⟩
    · rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    · rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    · simp [Ideal.relNorm_top]
  have hconst : ∀ J J' : Ideal (𝓞 K), J ≠ ⊥ → J' ≠ ⊥ → IdealIsCoprimeCondition K L m J J' →
      uniqueFactorizationMonoidInProof_2 K L ψ J = uniqueFactorizationMonoidInProof_2 K L ψ J' := by
    rintro J J' hJImpl hJ' ⟨a, b, A, B, ha, hb, hA, hB, isCoprimeAlgebraMap_2, hMatrixBound_2, heq⟩
    have hsa : Ideal.span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
    have hsbImpl : Ideal.span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hb.1
    have hnA : Ideal.relNorm (𝓞 K) A ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
    have hnB : Ideal.relNorm (𝓞 K) B ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
    have hpa : Ideal.span {a} * Ideal.relNorm (𝓞 K) A ≠ ⊥ := by
      rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hsa, hnA⟩
    have hpb : Ideal.span {b} * Ideal.relNorm (𝓞 K) B ≠ ⊥ := by
      rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hsbImpl, hnB⟩
    have e := congrArg (uniqueFactorizationMonoidInProof_2 K L ψ) heq
    rw [mulIdentity_87 ψ hpa hJImpl, mulIdentity_87 ψ hsa hnA, mulIdentity_87 ψ hpb hJ',
      mulIdentity_87 ψ hsbImpl hnB, hspanImpl a ha, hspanImpl b hb, idealEqOne hab ψ idealInProof_71 hA isCoprimeAlgebraMap_2,
      idealEqOne hab ψ idealInProof_71 hB hMatrixBound_2] at e
    simpa using e
  let χ : AlgebraMapCondition_5.QuotientCarrier K L m → ℂ := fun x => uniqueFactorizationMonoidInProof_2 K L ψ (Classical.choose (AlgebraMapCondition_5.quotientCarrierEqX x))
  have hχ : ∀ (J : Ideal (𝓞 K)) (hJImpl : J ≠ ⊥ ∧ IsCoprime J m),
      χ (AlgebraMapCondition_5.quotientCarrier_3 hJImpl) = uniqueFactorizationMonoidInProof_2 K L ψ J := by
    intro J hJImpl
    obtain ⟨hJ', heq⟩ := Classical.choose_spec (AlgebraMapCondition_5.quotientCarrierEqX (AlgebraMapCondition_5.quotientCarrier_3 (M := L) hJImpl))
    exact hconst _ _ hJ'.1 hJImpl.1 ((AlgebraMapCondition_5.quotientCarrier_5 hJ' hJImpl).mp heq)
  have hmem : ∀ x, χ x ∈ Set.range fun g : Gal(L/K) => (ψ g : ℂ) := by
    intro x
    obtain ⟨g, hg⟩ := existsGal_2 ψ (Classical.choose (AlgebraMapCondition_5.quotientCarrierEqX x))
    exact ⟨g, hg.symm⟩
  let f : AlgebraMapCondition_5.QuotientCarrier K L m → Set.range fun g : Gal(L/K) => (ψ g : ℂ) := fun x => ⟨χ x, hmem x⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨J, hJ0Impl, hJLeIsLocalRing, hJImpl⟩ := iNeIsCoprime ψ m hsurj g
    exact ⟨AlgebraMapCondition_5.quotientCarrier_3 (M := L) ⟨hJ0Impl, hJLeIsLocalRing⟩, Subtype.ext (by simp only [f, hχ, hJImpl])⟩
  have hbij : Function.Bijective f := hf.bijective_of_nat_card_le (by
    rw [AlgebraMapCondition_5.cardIdentity_23, hidx, cardEqFinrank_16 ψ hψ])
  constructor
  · intro h1
    have e : f (AlgebraMapCondition_5.quotientCarrier_3 (M := L) ⟨hI0, hIm⟩) = f (AlgebraMapCondition_5.quotientCarrier_3 (M := L) (AlgebraMapCondition_5.idealNeIsCoprime m)) :=
      Subtype.ext (by simp only [f, hχ, h1, topEqOne])
    exact (AlgebraMapCondition_5.quotientCarrier_5 _ _).mp (hbij.1 e)
  · exact h I hI0 hIm

theorem isCoprimeIffTop_2 (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (idealInProof_71 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K L p → m ≤ p)
    (hidx : cardQuotInProof K L m = Module.finrank K L)
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ IdealIsMaximalCondition K L p ∧ IsCoprime p m ∧ valuationBound_3 K L p = g} = ⊤)
    (h : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → uniqueFactorizationMonoidInProof_2 K L ψ I = 1 →
      IdealIsCoprimeCondition K L m I ⊤) :
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      (uniqueFactorizationMonoidInProof_2 K L ψ I = 1 ↔ IdealIsCoprimeCondition K L m I ⊤) := by
  classical
  intro I hI0 hIm
  have := quotientCarrier_11 m hidx
  have := AlgebraMapCondition_5.isCancelMulQuotientCarrier K L m
  have hWLeD : ∀ (J J' : Ideal (𝓞 K)) (hJImpl : J ≠ ⊥ ∧ IsCoprime J m) (hJ' : J' ≠ ⊥ ∧ IsCoprime J' m),
      uniqueFactorizationMonoidInProof_2 K L ψ J = uniqueFactorizationMonoidInProof_2 K L ψ J' → AlgebraMapCondition_5.quotientCarrier_3 (M := L) hJImpl = AlgebraMapCondition_5.quotientCarrier_3 hJ' := by
    intro J J' hJImpl hJ' heq
    obtain ⟨g, hg⟩ := existsGal_2 ψ J'
    obtain ⟨N, inlInr, hMatrixBound_9, hN⟩ := iNeIsCoprime ψ m hsurj g⁻¹
    have hNBound_4 : N ≠ ⊥ ∧ IsCoprime N m := ⟨inlInr, hMatrixBound_9⟩
    have honeImpl : (ψ g : ℂ) * ψ g⁻¹ = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    have h1 : uniqueFactorizationMonoidInProof_2 K L ψ (J * N) = 1 := by
      rw [mulIdentity_87 ψ hJImpl.1 inlInr, heq, hg, hN, honeImpl]
    have h2 : uniqueFactorizationMonoidInProof_2 K L ψ (J' * N) = 1 := by
      rw [mulIdentity_87 ψ hJ'.1 inlInr, hg, hN, honeImpl]
    have r1 := (AlgebraMapCondition_5.quotientCarrier_5 (M := L) (AlgebraMapCondition_5.mulNeIsCoprime hJImpl hNBound_4) (AlgebraMapCondition_5.idealNeIsCoprime m)).mpr
      (h _ (AlgebraMapCondition_5.mulNeIsCoprime hJImpl hNBound_4).1 (AlgebraMapCondition_5.mulNeIsCoprime hJImpl hNBound_4).2 h1)
    have r2 := (AlgebraMapCondition_5.quotientCarrier_5 (M := L) (AlgebraMapCondition_5.mulNeIsCoprime hJ' hNBound_4) (AlgebraMapCondition_5.idealNeIsCoprime m)).mpr
      (h _ (AlgebraMapCondition_5.mulNeIsCoprime hJ' hNBound_4).1 (AlgebraMapCondition_5.mulNeIsCoprime hJ' hNBound_4).2 h2)
    have e1 : AlgebraMapCondition_5.quotientCarrier_3 (M := L) hJImpl * AlgebraMapCondition_5.quotientCarrier_3 hNBound_4 = 1 := by
      rw [← AlgebraMapCondition_5.quotientCarrier_4, ← AlgebraMapCondition_5.quotientCarrier_2]; exact r1
    have e2 : AlgebraMapCondition_5.quotientCarrier_3 (M := L) hJ' * AlgebraMapCondition_5.quotientCarrier_3 hNBound_4 = 1 := by
      rw [← AlgebraMapCondition_5.quotientCarrier_4, ← AlgebraMapCondition_5.quotientCarrier_2]; exact r2
    exact mul_right_cancel (e1.trans e2.symm)
  have hV : ∀ v : Set.range (fun g : Gal(L/K) => (ψ g : ℂ)),
      ∃ J : Ideal (𝓞 K), (J ≠ ⊥ ∧ IsCoprime J m) ∧ uniqueFactorizationMonoidInProof_2 K L ψ J = v := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨J, hJ0Impl, hJLeIsLocalRing, hJImpl⟩ := iNeIsCoprime ψ m hsurj g
    exact ⟨J, ⟨hJ0Impl, hJLeIsLocalRing⟩, hJImpl⟩
  let G : Set.range (fun g : Gal(L/K) => (ψ g : ℂ)) → AlgebraMapCondition_5.QuotientCarrier K L m :=
    fun v => AlgebraMapCondition_5.quotientCarrier_3 (Classical.choose_spec (hV v)).1
  have hmem : ∀ J : Ideal (𝓞 K), uniqueFactorizationMonoidInProof_2 K L ψ J ∈ Set.range fun g : Gal(L/K) => (ψ g : ℂ) := by
    intro J
    obtain ⟨g, hg⟩ := existsGal_2 ψ J
    exact ⟨g, hg.symm⟩
  have hG : ∀ (J : Ideal (𝓞 K)) (hJImpl : J ≠ ⊥ ∧ IsCoprime J m),
      G ⟨uniqueFactorizationMonoidInProof_2 K L ψ J, hmem J⟩ = AlgebraMapCondition_5.quotientCarrier_3 hJImpl := fun J hJImpl =>
    hWLeD _ _ _ hJImpl (Classical.choose_spec (hV ⟨uniqueFactorizationMonoidInProof_2 K L ψ J, hmem J⟩)).2
  have hMvPolynomialEqZero : Function.Surjective G := by
    intro x
    obtain ⟨J, hJImpl, rfl⟩ := AlgebraMapCondition_5.quotientCarrierEqX x
    exact ⟨_, hG J hJImpl⟩
  have hbij : Function.Bijective G := hMvPolynomialEqZero.bijective_of_nat_card_le (by
    rw [AlgebraMapCondition_5.cardIdentity_23, hidx, cardEqFinrank_16 ψ hψ])
  constructor
  · exact h I hI0 hIm
  · intro hrel
    have e : G ⟨uniqueFactorizationMonoidInProof_2 K L ψ I, hmem I⟩ = G ⟨uniqueFactorizationMonoidInProof_2 K L ψ ⊤, hmem ⊤⟩ := by
      rw [hG I ⟨hI0, hIm⟩, hG ⊤ (AlgebraMapCondition_5.idealNeIsCoprime m)]
      exact (AlgebraMapCondition_5.quotientCarrier_5 _ _).mpr hrel
    have := congrArg Subtype.val (hbij.1 e)
    simpa [topEqOne] using this

end

end ArtinReciprocity

end DeductionImpl
