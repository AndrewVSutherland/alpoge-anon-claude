module

public import P.ResidueConePoints.PrimewiseSpans.OnePointEqSpan
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TowerConstants
public import P.ResidueConePoints.PrimewiseSpans.AevalIdentityEqCore
public import P.ResidueConePoints.TransvectionCones.AppIncGt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Trans

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones

open Classical in
theorem univEqAevalIdentity (w : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} (hn : 1 ≤ n)
    (hrp : r < (P : ℕ)) {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : MixedSampleSpace → 𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)}
    (hZImpl : IsUniformLocal Z) {a : ℝ≥0} (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, ZeroFreeHalfPlane.MeasurableCondition n (b β))
    (hc : ∀ β, ZeroFreeHalfPlane.MeasurableCondition n (c β)) (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ windowRange (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F)
    (hz : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) =
      w.lNeCard P n (fun x : 𝔅 × Fin (r + 1) => (a • artinLSeries_2 r (b x.1) (c x.1)) x.2)
        fun x ω => aevalIdentity_6 (((v.val + 1 : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2) (s : ℤ) :
    frobeniusLimit (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) z
        (((s : AlgebraicClosureZMod P)) : OnePoint (AlgebraicClosureZMod P)) =
      w.lNeCard P n (fun x : 𝔅 × Fin (r + 1) => ((3 * a) • matrixZModToNNReal r a (b x.1) (c x.1)) x.2)
        fun x ω => aevalIdentity_6 ((s : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2 := by
  haveI := (w.core P).dense
  set S := w.sys P h7 with hS
  set cc : Fin 3 → ℤ := fun v => ((v.val + 1 : ℕ) : ℤ) with hcc
  have hdimLe : 3 < (P : ℕ) := by omega
  have hvalImpl : ∀ v : Fin 3, ((cc v : ℤ) : ZMod (P : ℕ)).val = v.val + 1 := fun v => by
    simp only [hcc, Int.cast_natCast]
    exact ZMod.val_natCast_of_lt (by omega)
  have hcP : Function.Injective fun v => ((cc v : ℤ) : ZMod (P : ℕ)) := fun i j h => by
    have := congrArg ZMod.val h
    simp only [hvalImpl] at this
    exact Fin.ext (by omega)
  have hcKImpl : Function.Injective fun v => ((cc v : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := fun i j h => by
    apply hcP
    apply (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))).injective
    simpa [map_intCast] using h
  set X : ℤ → (w.core P).W'.M.F := fun t =>
    boxSum Finset.univ fun β => coneAevalIdentity S n (a • artinLSeries_2 r (b β) (c β)) (fun ω => Z ω β) t with hX
  have maxNonnegative_9 : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = (w.core P).evalEqZero_2 (X (cc v)) := by
    intro v
    rw [hz v]
    exact UnivProductUnivToNNRealLeToNNRealTheory.aevalIdentityEqCore w P h7 hZImpl _ (fun β => UnivProductUnivToNNRealLeToNNRealTheory.measurableInProof_8 a (hb β) (hc β)) (cc v)
  have h1 : frobeniusLimit (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)))
      z (((s : AlgebraicClosureZMod P)) : OnePoint (AlgebraicClosureZMod P)) = ArithmeticProofFramework.ResidueGeometry.hZImpl (P : ℕ) cc (fun v => (w.core P).evalEqZero_2 (X (cc v))) s := by
    unfold ArithmeticProofFramework.ResidueGeometry.hZImpl
    apply rangeConditionOnePointEq
    intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    have hex : ∃ i', ((cc i' : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = ((((i.val + 1 : ℕ) : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) :=
      ⟨i, rfl⟩
    rw [dif_pos hex, maxNonnegative_9 i]
    have hi : hex.choose = i := hcKImpl (OnePoint.coe_injective hex.choose_spec)
    rw [hi]
  have h2 := ZeroFreeHalfPlane.appIncGt (w.core P) cc hcKImpl (fun v => X (cc v)) s
  have hRangeBoundEqOnePoint : ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.rangeBound (P : ℕ) cc = {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} := by
    ext u
    simp only [ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.rangeBound, ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.existsIdealMvPolynomial, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero, hcc]
    norm_num
    tauto
  have h3 : ArithmeticProofFramework.ResidueGeometry.hZImpl (P : ℕ) cc (fun v => X (cc v)) s =
      fibZMod (P : ℕ) {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} (fun v => X (onePointZMod_34 v))
        (OnePoint.some (s : ZMod (P : ℕ))) := by
    rw [ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.univIdentity_3 (w := fun v => X (onePointZMod_34 v)) (fun i => ?_) s, hRangeBoundEqOnePoint]
    all_goals first
      | rfl
      | (show X (onePointZMod_34 (((cc i : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = X (cc i)
         congr 1
         change (((cc i : ℤ) : ZMod (P : ℕ)).val : ℤ) = cc i
         rw [hvalImpl i])
  have h4 := onePointEqSpan S w.fueterPolyaConjectureStatement hn hdimLe hrp hZImpl ha b c hb hc hb01 hbs hcb s
  rw [h1, ← h2, h3, h4]
  exact (UnivProductUnivToNNRealLeToNNRealTheory.aevalIdentityEqCore w P h7 hZImpl _
    (fun β => UnivProductUnivToNNRealLeToNNRealTheory.matrixZModToNNReal_2 ha (hb β) (hc β) (hb01 β) fun j μ h => ⟨(hbs β j μ h).2.1, (hbs β j μ h).2.2⟩) s).symm

end ArtinLSeries.GaloisConjugateShifts
