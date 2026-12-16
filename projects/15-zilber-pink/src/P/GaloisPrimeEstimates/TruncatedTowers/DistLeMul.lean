module
public import P.GaloisPrimeEstimates.TruncatedTowers.Submodule2
public import P.BoxTileEstimates.PrimePowerDigitExpansions.LocIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem spanEqZero_7 {A : ArithmeticGaussianGeometry} {σ : Type} (s : Finset σ) (u : σ → A.M.F) (hu : ∀ i ∈ s, (u i).firstMoment = 0) :
    (boxSum s u).firstMoment = 0 := by
  unfold boxSum
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).firstMoment = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).firstMoment = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : A.M.F).firstMoment = 0
      rw [← RadialMetricAction.valueEqZero_3 (0 : A.M.F), L2Filtration.mulIdentity_2]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [L2Filtration.addIdentity, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

namespace PrimesSubmoduleZModTopData
variable (L : PrimesSubmoduleZModTopData)

theorem truncGt (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {Lp : ℕ} (t : TowerConstantsImpl g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.SignIdentityWittVectorCondition c sc g t G₀ e₀ ε₀) (hnpos : 0 < L.n)
    (submoduleSubmoduleZMod : ∀ r k, w.NeZeroSubmoduleZModDigitsData sc.ω (L.submoduleInProof_18 k) sc.n (t.trunc r).of_applyInProof G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ k, MixedSampleSpace → ZMod (L.submoduleInProof_18 k)) (hZImpl : ∀ k < L.n, IsUniformLocal (Z k)) (V : Fin L.n → MixedSampleSpace → ℤ)
    (hV : ∀ k : Fin L.n, V k = lieLeNorm (Z k)) :
    w.SubmoduleZModCondition sc (fun α : Fin L.n => (t.trunc (L.n - α)).of_applyInProof) V
      (boxSum (Finset.range L.n) fun k => (submoduleSubmoduleZMod (L.n - k) k).Y (Z k)) := by
  classical
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((submoduleSubmoduleZMod (L.n - 0) 0).names (Z 0) (hZImpl 0 hnpos))
  have hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T := by
    have := hF.card_le
    have := Real.add_one_le_exp sc.T
    linarith
  let a : Fin L.n → ℕ → ℝ → ℝ≥0 := fun α => (t.trunc (L.n - α)).of_applyInProof
  let e : ℕ → Fin L.n := fun k => if h : k < L.n then ⟨k, h⟩ else ⟨0, hnpos⟩
  have he : ∀ k (hk : k < L.n), e k = ⟨k, hk⟩ := fun k hk => dif_pos hk
  let J : ∀ k, w.NeZeroSubmoduleZModDigitsData sc.ω (L.submoduleInProof_18 k) sc.n (a (e k)) G₀ G₀ e₀ sc.τ ε₀ := fun k => submoduleSubmoduleZMod (L.n - (e k : ℕ)) k
  have hptImpl : (boxSum (Finset.range L.n) fun k => (J k).Y (Z k)) =
      boxSum (Finset.range L.n) fun k => (submoduleSubmoduleZMod (L.n - k) k).Y (Z k) := by
    refine spanIdentity _ fun k hk => ?_
    show (submoduleSubmoduleZMod (L.n - (e k : ℕ)) k).Y (Z k) = _
    rw [he k (Finset.mem_range.1 hk)]
  have hcard : (Finset.range L.n).card ≤ L.n + 1 := by
    rw [Finset.card_range]
    omega
  have hinj : ∀ i ∈ Finset.range L.n, ∀ j ∈ Finset.range L.n, e i = e j → i = j := by
    intro i hi j hj hij
    rw [he i (Finset.mem_range.1 hi), he j (Finset.mem_range.1 hj)] at hij
    exact congrArg Fin.val hij
  have ha0 : ∀ α, (∀ i ∈ Finset.range L.n, e i ≠ α) → a α = 0 := fun α hα =>
    absurd (he α α.2) (hα α (Finset.mem_range.2 α.2))
  have ha : ∀ α, MeasurableCondition sc.n (a α) := fun α => t.measurableConditionTrunc ((Nat.sub_le _ _).trans hF.addBound_6)
  have hZ' : ∀ k ∈ Finset.range L.n, IsUniformLocal (Z k) := fun k hk => hZImpl k (Finset.mem_range.1 hk)
  have hV' : ∀ k ∈ Finset.range L.n, V (e k) = lieLeNorm (Z k) := by
    intro k hk
    rw [he k (Finset.mem_range.1 hk)]
    exact hV ⟨k, Finset.mem_range.1 hk⟩
  have h1 : ((L.n + 1 : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by push_cast; linarith [hF.share]
  have h2 : 60 * ((L.n + 1 : ℕ) : ℝ) * e₀ ≤ sc.e := by push_cast; linarith [hF.hCardBound_6]
  have h3 : ((L.n + 1 : ℕ) : ℝ) ≤ Real.exp sc.T := by push_cast; linarith
  have h4 : 10 ^ 5 * ((L.n + 1 : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by push_cast; linarith [hF.hAlgebraMapBound]
  have key := w.spanGt (sc := sc) (Finset.range L.n) hcard (by omega) e hinj a ha0 ha J hε₀ Z hZ' V hV'
    hF.hValuePos_8 h1 h2 hF.hOneBound_3 hF.hLogBound_6 h3 h4
  rw [hptImpl] at key
  exact key

theorem distLeMul_15 (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {Lp : ℕ} (t : TowerConstantsImpl g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.SignIdentityWittVectorCondition c sc g t G₀ e₀ ε₀) (hnpos : 0 < L.n)
    (submoduleSubmoduleZMod : ∀ r k, w.NeZeroSubmoduleZModDigitsData sc.ω (L.submoduleInProof_18 k) sc.n (t.trunc r).of_applyInProof G₀ G₀ e₀ sc.τ ε₀) (γ γ₀ : mixedRenamingGroup)
    (hγ : ∀ k < L.n, moveVar γ (L.X k) = mvPolynomialPolynomial_2 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lieLeNorm L.R ω)
    (linkInProof_2 : ∀ k < L.n, eventProbability (fun ω => lieLeNorm (moveVar γ₀ (mvPolynomialPolynomial_2 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lieLeNorm L.R ω)) ω ≠
      L.small (lieLeNorm L.R) k ω) ≤ L.n / (L.u : ℝ)) :
    dist (boxSum (Finset.range L.n) fun k => (submoduleSubmoduleZMod (L.n - k) k).Y (moveVar γ₀ (moveVar γ (L.X k))))
      (boxSum (Finset.range L.n) fun k => (submoduleSubmoduleZMod (L.n - k) k).Y (submoduleInProof_2 (L.submoduleInProof_18 k) (L.small (L.submoduleInProof_73 1) k))) ≤ 20 * sc.e := by
  classical
  have htop1 : L.submoduleInProof_73 1 = lieLeNorm L.R := by
    funext ω
    simp [submoduleInProof_73]
  have trdegEqAdd := L.truncGt w t hF hnpos submoduleSubmoduleZMod (fun k => moveVar γ₀ (moveVar γ (L.X k)))
    (fun k hk => ((L.unpairPairValuationIdentity hk).locInProof γ).locInProof γ₀) (fun α => lieLeNorm (moveVar γ₀ (moveVar γ (L.X α)))) (fun α => rfl)
  have trdegEqM := L.truncGt w t hF hnpos submoduleSubmoduleZMod (fun k => submoduleInProof_2 (L.submoduleInProof_18 k) (L.small (L.submoduleInProof_73 1) k))
    (fun k hk => L.submoduleGt_9 (Or.inr rfl) hk) (fun α => L.small (L.submoduleInProof_73 1) α)
    (fun α => (L.submoduleEqSmall (Or.inr rfl) α.2).symm)
  have hu : (0 : ℝ) < L.u := by exact_mod_cast pow_pos L.q₀.2.pos L.b
  have hCardEqDivLeIff : 8 * ((L.n : ℝ) + 1) ≤ sc.τ * L.u := (div_le_iff₀ hu).1 hF.hCardBound_4
  refine PairMemDomUpperData.SubmoduleZModCondition.filterLeDist w trdegEqAdd trdegEqM (fun α => ?_) (fun P hP => ?_)
  · have h := linkInProof_2 α α.2
    rw [← hγ α α.2, ← htop1] at h
    refine h.trans ?_
    rw [div_le_iff₀ hu]
    linarith
  · obtain ⟨E₀, hByIdentity_13, hSubmoduleEqBy_2⟩ := L.expIdentityLeCard (k := L.n) le_rfl ((P : ℕ) ^ sc.n)
    let res : (Fin (L.n + 1) → ZMod ((P : ℕ) ^ sc.n)) →+ (Fin L.n → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun f => f ∘ Fin.castSucc, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hres : Function.Surjective res := fun g₀ =>
      ⟨Fin.snoc (α := fun _ => ZMod ((P : ℕ) ^ sc.n)) g₀ 0, funext fun i => by simp [res]⟩
    have hU : IsUniformLocal (fun ω (α : Fin L.n) => E₀ ω (Fin.castSucc α)) := hByIdentity_13.comp (cardEqFintypeCardCardSubtype res hres)
    refine ⟨fun α => moveVar γ₀ (moveVar γ fun ω => E₀ ω (Fin.castSucc α)), (hU.locInProof γ).locInProof γ₀, fun α => ?_⟩
    let A : MixedSampleSpace → Prop := fun ω => E₀ ω (Fin.castSucc α) ≠ submoduleInProof_2 _ (lieLeNorm (L.X α)) ω
    have hA : Loc A := by
      have h1 : Loc (fun ω => E₀ ω (Fin.castSucc α)) := Loc.comp hByIdentity_13.1 (fun f => f (Fin.castSucc α))
      have h2 : Loc (submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm (L.X α))) :=
        Loc.comp (L.unpairPairValuationIdentity α.2).1 (fun x => ((x.val : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
      exact Loc.comp (Loc.evalEqZero h1 h2) (fun p => p.1 ≠ p.2)
    have hpr : eventProbability (fun ω => moveVar γ₀ (moveVar γ fun ω => E₀ ω (Fin.castSucc α)) ω ≠
        submoduleInProof_2 _ (lieLeNorm (moveVar γ₀ (moveVar γ (L.X α)))) ω) = eventProbability A := by
      show eventProbability (moveVar γ₀ (moveVar γ A)) = eventProbability A
      rw [locIdentity_2 γ₀ (hA.locInProof γ), locIdentity_2 γ hA]
    rw [hpr]
    have hmono : eventProbability A ≤ eventProbability (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ L.n ∧
        E₀ ω j ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (L.submoduleInProof_84 L.n j) ω) := by
      unfold eventProbability
      refine MeasureTheory.measureReal_mono ?_
      intro ω hω
      refine ⟨Fin.castSucc α, by simp only [Fin.coe_castSucc]; exact Nat.ne_of_lt α.2, ?_⟩
      have e1 : L.submoduleInProof_84 L.n (Fin.castSucc α) = lieLeNorm (L.X α) := by
        simp only [submoduleInProof_84, Fin.coe_castSucc, if_pos α.2]
      rw [e1]
      exact hω
    refine hmono.trans (hSubmoduleEqBy_2.trans ?_)
    have hq₀ : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
    have hB : ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ (L.B₀ : ℝ) := by
      push_cast [PrimesSubmoduleZModTopData.B₀]
      exact pow_le_pow_right₀ hq₀ (by have := L.hAddBound_2; omega)
    have hCastPosIdentity : 0 < ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := pow_pos (by linarith) _
    have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n := by push_cast; ring
    have t1 : 2 * ((L.n : ℝ) + 1) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / L.B₀ ≤
        2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
      rw [hm]
      exact div_le_div_of_nonneg_left (by positivity) hCastPosIdentity hB
    have t2 : 2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ =
        (4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) / 2 := by ring
    have t3Impl : ((L.n : ℝ) + 1) / L.u ≤ sc.τ / 8 := by
      rw [div_le_iff₀ hu]
      linarith
    have hh := hF.expIdentityBound P hP
    have := sc.valuePos_2
    linarith

end PrimesSubmoduleZModTopData
end ZeroFreeHalfPlane
