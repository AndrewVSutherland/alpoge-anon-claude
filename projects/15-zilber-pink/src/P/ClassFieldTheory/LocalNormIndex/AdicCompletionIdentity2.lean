import Mathlib
import P.ClassFieldTheory.LocalNormIndex.IsUnit
import P.ClassFieldTheory.LocalNormIndex.SubMemAdd
import P.ClassFieldTheory.HerbrandQuotients.CardIdentity
import P.ClassFieldTheory.LocalNormIndex.GalMemAdd
import P.ClassFieldTheory.LocalNormIndex.ArithmeticActionMemAdd
import P.ClassFieldTheory.LocalNormIndex.AdicCompletionMemAdd
import P.ClassFieldTheory.LocalNormIndex.RangeIdentity

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace LocalImpl

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem adicCompletionIdentity (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ weierstrassPIdentity K M v α i → y ∈ weierstrassPIdentity K M v α j →
      x * y ∈ weierstrassPIdentity K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) :
    (∀ u : (v.adicCompletion K ⊗[K] M)ˣ, (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ weierstrassPIdentity K M v α j →
      arithmeticActionImpl K M (v.adicCompletion K) σ u = u →
        ∃ w : (v.adicCompletion K ⊗[K] M)ˣ, (w : (v.adicCompletion K ⊗[K] M)) - 1 ∈ weierstrassPIdentity K M v α j ∧
          idealEqLog K M (v.adicCompletion K) w = u) ∧
    (∀ u : (v.adicCompletion K ⊗[K] M)ˣ, (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ weierstrassPIdentity K M v α j →
      idealEqLog K M (v.adicCompletion K) u = 1 →
        ∃ w : (v.adicCompletion K ⊗[K] M)ˣ, (w : (v.adicCompletion K ⊗[K] M)) - 1 ∈ weierstrassPIdentity K M v α j ∧
          (u : (v.adicCompletion K ⊗[K] M)) * arithmeticActionImpl K M (v.adicCompletion K) σ w = w) := by
  classical
  have hM : ∀ (k : ℤ) (z w : (v.adicCompletion K ⊗[K] M)), z ∈ weierstrassPIdentity K M v α k → w - 1 ∈ weierstrassPIdentity K M v α j →
      z * w ∈ weierstrassPIdentity K M v α k := by
    intro k z w hz hw
    have h1 : z * w = z + z * (w - 1) := by ring
    rw [h1]
    exact add_mem hz (unfoldAddSubgroupLe α (show k ≤ k + j - c by omega) (hmul k j z (w - 1) hz hw))
  obtain ⟨val, hvalImpl⟩ : ∃ f : Additive (subgroupAdicCompletion K M v α j) → (v.adicCompletion K ⊗[K] M),
      ∀ x, f x = (((Additive.toMul x : subgroupAdicCompletion K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) := ⟨_, fun _ => rfl⟩
  have hinj : Function.Injective val := by
    intro x y h
    rw [hvalImpl, hvalImpl] at h
    exact Additive.toMul.injective (Subtype.ext (Units.ext h))
  have haddImpl : ∀ x y, val (x + y) = val x * val y := by
    intro x y; rw [hvalImpl, hvalImpl, hvalImpl]; rfl
  have hzeroImpl : val 0 = 1 := by rw [hvalImpl]; rfl
  have hneg : ∀ x, val (-x) * val x = 1 := by
    intro x; rw [← haddImpl, neg_add_cancel, hzeroImpl]
  have hSubEqBy_9 : ∀ x, val x - 1 ∈ weierstrassPIdentity K M v α j := by
    intro x; rw [hvalImpl]; exact (adicCompletionIff α hα c hmul j hj _).1 (Additive.toMul x).2
  have hmkImpl : ∀ z : (v.adicCompletion K ⊗[K] M), z - 1 ∈ weierstrassPIdentity K M v α j → ∃ x, val x = z := by
    intro z hz
    have hu : IsUnit z := by simpa using isUnitInProof_28 α hα c hmul j hj (z - 1) hz
    refine ⟨Additive.ofMul ⟨hu.unit, (adicCompletionIff α hα c hmul j hj _).2 ?_⟩, ?_⟩
    · rw [IsUnit.unit_spec]; exact hz
    · rw [hvalImpl]; exact IsUnit.unit_spec hu
  choose T hT using fun x => hmkImpl (arithmeticActionImpl K M (v.adicCompletion K) σ (val x)) (by
    rw [show arithmeticActionImpl K M (v.adicCompletion K) σ (val x) - 1 = arithmeticActionImpl K M (v.adicCompletion K) σ (val x - 1) by rw [map_sub, map_one]]
    exact arithmeticActionMembership_5 α σ j _ (hSubEqBy_9 x))
  let S : AddMonoid.End (Additive (subgroupAdicCompletion K M v α j)) :=
    { toFun := T
      map_zero' := hinj (by rw [hT, hzeroImpl, map_one])
      map_add' := fun x y => hinj (by rw [hT, haddImpl, haddImpl, hT, hT, map_mul]) }
  have hS : ∀ x, val (S x) = arithmeticActionImpl K M (v.adicCompletion K) σ (val x) := fun x => hT x
  have hSp : ∀ (k : ℕ) x, val ((S ^ k) x) = arithmeticActionImpl K M (v.adicCompletion K) (σ ^ k) (val x) := by
    intro k
    induction k with
    | zero => intro x; rw [pow_zero, pow_zero, arithmeticActionEqEval]; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', arithmeticActionIdentity, ← ih, ← hS]
      rfl
  have hMatrixBound_9 : ∀ (m : ℕ) x, val ((∑ i ∈ Finset.range m, S ^ i) x) =
      ∏ i ∈ Finset.range m, arithmeticActionImpl K M (v.adicCompletion K) (σ ^ i) (val x) := by
    intro m
    induction m with
    | zero => intro x; rw [Finset.sum_range_zero, Finset.prod_range_zero]; exact hzeroImpl
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih, ← hSp, ← haddImpl]
      rfl
  have hN : ∀ x, val (AddMonoidEndTheory.addMonoidEndInProof S (orderOf σ) x) = idealEqLog K M (v.adicCompletion K) (val x) := by
    intro x
    rw [rangeIdentity_151 σ hσ, ← hMatrixBound_9]
    rfl
  have hS1 : ∀ x, val (S x) - 1 = arithmeticActionImpl K M (v.adicCompletion K) σ (val x - 1) := by
    intro x; rw [hS, map_sub, map_one]
  obtain ⟨submoduleExpIdentity_4, hFDivisibility⟩ : ∃ submoduleExpIdentity_4 : ℕ → AddSubgroup (Additive (subgroupAdicCompletion K M v α j)),
      ∀ r x, x ∈ submoduleExpIdentity_4 r ↔ val x - 1 ∈ weierstrassPIdentity K M v α (j + r) := by
    refine ⟨fun r =>
      { carrier := {x | val x - 1 ∈ weierstrassPIdentity K M v α (j + r)}
        add_mem' := fun {a b} ha hb => by
          have ha' : val a - 1 ∈ weierstrassPIdentity K M v α (j + r) := ha
          have hb' : val b - 1 ∈ weierstrassPIdentity K M v α (j + r) := hb
          show val (a + b) - 1 ∈ weierstrassPIdentity K M v α (j + r)
          have h1 : val (a + b) - 1 = (val a - 1) * val b + (val b - 1) := by rw [haddImpl]; ring
          rw [h1]
          exact add_mem (hM _ _ _ ha' (hSubEqBy_9 b)) hb'
        zero_mem' := by
          show val 0 - 1 ∈ weierstrassPIdentity K M v α (j + r)
          rw [hzeroImpl, sub_self]; exact zero_mem _
        neg_mem' := fun {a} ha => by
          have ha' : val a - 1 ∈ weierstrassPIdentity K M v α (j + r) := ha
          show val (-a) - 1 ∈ weierstrassPIdentity K M v α (j + r)
          have h1 : val (-a) - 1 = (-(val a - 1)) * val (-a) := by
            have := hneg a
            linear_combination this
          rw [h1]
          exact hM _ _ _ (neg_mem ha') (hSubEqBy_9 (-a)) }, fun r x => Iff.rfl⟩
  have hcast : ∀ r : ℕ, j + ((r + 1 : ℕ) : ℤ) = j + r + 1 := by intro r; push_cast; ring
  have hpowImpl : S ^ orderOf σ = 1 := by
    refine DFunLike.ext _ _ (fun x => hinj ?_)
    rw [hSp, pow_orderOf_eq_one, arithmeticActionEqEval]
    rfl
  have hanti : ∀ r, submoduleExpIdentity_4 (r + 1) ≤ submoduleExpIdentity_4 r := by
    intro r x hx
    rw [hFDivisibility] at hx ⊢
    exact unfoldAddSubgroupLe α (by push_cast; omega) hx
  have htop : submoduleExpIdentity_4 0 = ⊤ := by
    refine eq_top_iff.2 (fun x _ => ?_)
    rw [hFDivisibility]; simpa using hSubEqBy_9 x
  have hMem_33 : ∀ r x, x ∈ submoduleExpIdentity_4 r → S x ∈ submoduleExpIdentity_4 r := by
    intro r x hx
    rw [hFDivisibility] at hx ⊢
    rw [hS1]; exact arithmeticActionMembership_5 α σ _ _ hx
  have hsep : ∀ x, (∀ r, x ∈ submoduleExpIdentity_4 r) → x = 0 := by
    intro x hx
    apply hinj
    rw [hzeroImpl]
    refine sub_eq_zero.1 (xEqZero_26 α hα _ (fun k => ?_))
    rcases le_or_gt k j with hk | hk
    · have := (hFDivisibility 0 x).1 (hx 0)
      simp only [Nat.cast_zero, add_zero] at this
      exact unfoldAddSubgroupLe α hk this
    · have := (hFDivisibility (k - j).toNat x).1 (hx _)
      rwa [show j + ((k - j).toNat : ℤ) = k by omega] at this
  have hcomp : ∀ y : ℕ → Additive (subgroupAdicCompletion K M v α j), (∀ r, y r ∈ submoduleExpIdentity_4 r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ submoduleExpIdentity_4 r := by
    intro y hy
    obtain ⟨s, hs⟩ := subMemAdd_2 α hα j (fun r => val (∑ i ∈ Finset.range r, y i)) (fun r => by
      show val (∑ i ∈ Finset.range (r + 1), y i) - val (∑ i ∈ Finset.range r, y i) ∈ _
      rw [Finset.sum_range_succ, haddImpl]
      have h1 : val (∑ i ∈ Finset.range r, y i) * val (y r) - val (∑ i ∈ Finset.range r, y i) =
          (val (y r) - 1) * val (∑ i ∈ Finset.range r, y i) := by ring
      rw [h1]
      exact hM _ _ _ ((hFDivisibility r _).1 (hy r)) (hSubEqBy_9 _))
    have hs0 : s - 1 ∈ weierstrassPIdentity K M v α j := by
      have := hs 0
      simpa [Finset.sum_range_zero, hzeroImpl] using this
    obtain ⟨mvPolynomialBound_2, hsx⟩ := hmkImpl s hs0
    refine ⟨mvPolynomialBound_2, fun r => ?_⟩
    rw [hFDivisibility, sub_eq_add_neg mvPolynomialBound_2, haddImpl, hsx]
    have hq := hneg (∑ i ∈ Finset.range r, y i)
    have h1 : s * val (-∑ i ∈ Finset.range r, y i) - 1 =
        (s - val (∑ i ∈ Finset.range r, y i)) * val (-∑ i ∈ Finset.range r, y i) := by
      linear_combination hq
    rw [h1]
    exact hM _ _ _ (hs r) (hSubEqBy_9 _)
  have hSubIdentity_65 : ∀ y, (1 - S) y = y - S y := fun y => rfl
  have g0Impl : ∀ r x, x ∈ submoduleExpIdentity_4 r → S x - x ∈ submoduleExpIdentity_4 (r + 1) →
      ∃ y ∈ submoduleExpIdentity_4 r, x - AddMonoidEndTheory.addMonoidEndInProof S (orderOf σ) y ∈ submoduleExpIdentity_4 (r + 1) := by
    intro r x hx hOneLeAlgebraMap
    rw [hFDivisibility] at hx hOneLeAlgebraMap
    rw [hcast] at hOneLeAlgebraMap
    have hi : (c : ℤ) < j + r := by omega
    have hq := hneg x
    have h2 : arithmeticActionImpl K M (v.adicCompletion K) σ (val x - 1) - (val x - 1) ∈ weierstrassPIdentity K M v α (j + r + 1) := by
      rw [sub_eq_add_neg (S x), haddImpl, hS] at hOneLeAlgebraMap
      have h1 : arithmeticActionImpl K M (v.adicCompletion K) σ (val x - 1) - (val x - 1) =
          (arithmeticActionImpl K M (v.adicCompletion K) σ (val x) * val (-x) - 1) * val x := by
        rw [map_sub, map_one]; linear_combination (-(arithmeticActionImpl K M (v.adicCompletion K) σ (val x))) * hq
      rw [h1]; exact hM _ _ _ hOneLeAlgebraMap (hSubEqBy_9 x)
    obtain ⟨b, hb, hab⟩ := galMemAdd α hα σ hσ (j + r) (val x - 1) hx h2
    have hbj : b ∈ weierstrassPIdentity K M v α j := unfoldAddSubgroupLe α (by omega) hb
    obtain ⟨y, hy⟩ := hmkImpl (1 + b) (by simpa using hbj)
    refine ⟨y, ?_, ?_⟩
    · rw [hFDivisibility, hy]; simpa using hb
    · rw [hFDivisibility, hcast, sub_eq_add_neg x, haddImpl]
      have hq' := hneg (AddMonoidEndTheory.addMonoidEndInProof S (orderOf σ) y)
      rw [hN, hy] at hq'
      have hc := adicCompletionMemAdd α c hmul (j + r) hi b hb
      have h1 : val x * val (-AddMonoidEndTheory.addMonoidEndInProof S (orderOf σ) y) - 1 =
          ((val x - 1 - ∑ τ : Gal(M/K), arithmeticActionImpl K M (v.adicCompletion K) τ b) -
            (idealEqLog K M (v.adicCompletion K) (1 + b) - (1 + ∑ τ : Gal(M/K), arithmeticActionImpl K M (v.adicCompletion K) τ b))) *
            val (-AddMonoidEndTheory.addMonoidEndInProof S (orderOf σ) y) := by
        linear_combination hq'
      rw [h1]
      exact hM _ _ _ (sub_mem hab hc) (hSubEqBy_9 _)
  have g1 : ∀ r x, x ∈ submoduleExpIdentity_4 r → AddMonoidEndTheory.addMonoidEndInProof S (orderOf σ) x ∈ submoduleExpIdentity_4 (r + 1) →
      ∃ y ∈ submoduleExpIdentity_4 r, x - (y - S y) ∈ submoduleExpIdentity_4 (r + 1) := by
    intro r x hx isIntegralInProof_183
    rw [hFDivisibility] at hx isIntegralInProof_183
    rw [hcast, hN] at isIntegralInProof_183
    have hi : (c : ℤ) < j + r := by omega
    have hc := adicCompletionMemAdd α c hmul (j + r) hi (val x - 1) hx
    rw [add_sub_cancel] at hc
    have htrImpl : ∑ τ : Gal(M/K), arithmeticActionImpl K M (v.adicCompletion K) τ (val x - 1) ∈ weierstrassPIdentity K M v α (j + r + 1) := by
      have h1 : ∑ τ : Gal(M/K), arithmeticActionImpl K M (v.adicCompletion K) τ (val x - 1) = (idealEqLog K M (v.adicCompletion K) (val x) - 1) -
          (idealEqLog K M (v.adicCompletion K) (val x) - (1 + ∑ τ : Gal(M/K), arithmeticActionImpl K M (v.adicCompletion K) τ (val x - 1))) := by ring
      rw [h1]; exact sub_mem isIntegralInProof_183 hc
    obtain ⟨b, hb, hab⟩ := arithmeticActionMemAdd α hα σ hσ (j + r) (val x - 1) hx htrImpl
    have hbj : b ∈ weierstrassPIdentity K M v α j := unfoldAddSubgroupLe α (by omega) hb
    obtain ⟨y, hy⟩ := hmkImpl (1 + b) (by simpa using hbj)
    refine ⟨y, ?_, ?_⟩
    · rw [hFDivisibility, hy]; simpa using hb
    · rw [hFDivisibility, hcast, show x - (y - S y) = x + S y + -y by abel, haddImpl, haddImpl, hS, hy]
      have hq := hneg y
      rw [hy] at hq
      have hMapZeroDistinct : arithmeticActionImpl K M (v.adicCompletion K) σ b ∈ weierstrassPIdentity K M v α (j + r) := arithmeticActionMembership_5 α σ _ _ hb
      have hprodImpl : (val x - 1) * arithmeticActionImpl K M (v.adicCompletion K) σ b ∈ weierstrassPIdentity K M v α (j + r + 1) :=
        unfoldAddSubgroupLe α (by omega) (hmul _ _ _ _ hx hMapZeroDistinct)
      have h1 : val x * arithmeticActionImpl K M (v.adicCompletion K) σ (1 + b) * val (-y) - 1 =
          ((val x - 1 - (b - arithmeticActionImpl K M (v.adicCompletion K) σ b)) + (val x - 1) * arithmeticActionImpl K M (v.adicCompletion K) σ b) * val (-y) := by
        rw [map_add, map_one]; linear_combination hq
      rw [h1]
      exact hM _ _ _ (add_mem hab hprodImpl) (hSubEqBy_9 _)
  have hH := cardIdentity_77 S (orderOf σ) hpowImpl submoduleExpIdentity_4 hanti htop hMem_33 hsep hcomp g0Impl g1
  have key0Impl : ∀ x, S x = x → ∃ y, AddMonoidEndTheory.addMonoidEndInProof S (orderOf σ) y = x := by
    intro x hx
    have hx' : x ∈ (1 - S).ker := by
      show (1 - S) x = 0
      rw [hSubIdentity_65, hx, sub_self]
    have hsub : Subsingleton (AddMonoidEndTheory.submoduleField S (orderOf σ)) := (Nat.card_eq_one_iff_unique.mp hH.1).1
    have h0 : ((⟨x, hx'⟩ : (1 - S).ker) :
        (1 - S).ker ⧸ (AddMonoidEndTheory.addMonoidEndInProof S (orderOf σ)).range.addSubgroupOf (1 - S).ker) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    exact AddMonoidHom.mem_range.1 h0
  have key1Impl : ∀ x, AddMonoidEndTheory.addMonoidEndInProof S (orderOf σ) x = 0 → ∃ y, y - S y = x := by
    intro x hx
    have hx' : x ∈ (AddMonoidEndTheory.addMonoidEndInProof S (orderOf σ)).ker := by
      show AddMonoidEndTheory.addMonoidEndInProof S (orderOf σ) x = 0
      exact hx
    have hsub : Subsingleton (AddMonoidEndTheory.KerRangeCarrier S (orderOf σ)) := (Nat.card_eq_one_iff_unique.mp hH.2).1
    have h0 : ((⟨x, hx'⟩ : (AddMonoidEndTheory.addMonoidEndInProof S (orderOf σ)).ker) :
        (AddMonoidEndTheory.addMonoidEndInProof S (orderOf σ)).ker ⧸ (1 - S).range.addSubgroupOf (AddMonoidEndTheory.addMonoidEndInProof S (orderOf σ)).ker) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.1 h0
    exact ⟨y, by rw [← hSubIdentity_65]; exact hy⟩
  refine ⟨fun u hu hfix => ?_, fun u hu sqrtLog_7 => ?_⟩
  · obtain ⟨x, hx⟩ := hmkImpl u hu
    obtain ⟨y, hy⟩ := key0Impl x (hinj (by rw [hS, hx]; exact hfix))
    refine ⟨((Additive.toMul y : subgroupAdicCompletion K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ), by rw [← hvalImpl]; exact hSubEqBy_9 y, ?_⟩
    rw [← hvalImpl, ← hN, hy, hx]
  · obtain ⟨x, hx⟩ := hmkImpl u hu
    obtain ⟨y, hy⟩ := key1Impl x (hinj (by rw [hN, hx, hzeroImpl]; exact sqrtLog_7))
    refine ⟨((Additive.toMul y : subgroupAdicCompletion K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ), by rw [← hvalImpl]; exact hSubEqBy_9 y, ?_⟩
    rw [← hvalImpl, ← hx, ← hS, ← haddImpl, ← hy, sub_add_cancel]


end LocalImpl

end NormIndex

end ArtinReciprocity

end DeductionImpl
