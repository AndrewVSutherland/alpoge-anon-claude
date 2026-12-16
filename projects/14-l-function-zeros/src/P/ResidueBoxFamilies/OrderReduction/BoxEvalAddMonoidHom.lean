module

public import P.RationalPointApproximation.BoxShearEstimates.TgtBox

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

def sumLeMul_3 {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → FamImpl w Γ) : FamImpl w Γ :=
  (Finset.univ.toList.map F).foldr add aevalIff

private theorem cardCardCongr_2 {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {f : Γ → Δ}
    (hf : SubmoduleCondition_3 f) (g : Δ ≃ Δ') : SubmoduleCondition_3 (g ∘ f) := by
  intro c
  have h1 : Nat.card {x // (g ∘ f) x = c} = Nat.card {x // f x = g.symm c} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      simp only [Function.comp_apply]
      exact (Equiv.eq_symm_apply g).symm)
  rw [h1, ← Fintype.card_congr g]
  exact hf _

private theorem cardKer {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    [Fintype H] (f : G →+ H) (hf : Function.Surjective f) : SubmoduleCondition_3 f := by
  intro c
  obtain ⟨x₀, hx₀⟩ := hf c
  have h1 : Nat.card {x // f x = c} = Nat.card f.ker := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1 - x₀, by simp [AddMonoidHom.mem_ker, x.2, hx₀]⟩
        invFun := fun y => ⟨y.1 + x₀, by simp [(AddMonoidHom.mem_ker).1 y.2, hx₀]⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp }
  have h2 : f.ker.index = Fintype.card H := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective f hf, AddSubgroup.card_top,
      Nat.card_eq_fintype_card]
  rw [h1, ← h2, AddSubgroup.card_mul_index, Nat.card_eq_fintype_card]

def proj {σ : Type} {Q : σ → ℕ} (α : σ) (X : Box Q) : ZMod (Q α) := X α

theorem projInProof_2 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] (α : σ) :
    SubmoduleCondition_3 (proj (Q := Q) α) := by
  show SubmoduleCondition_3 (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α : Box Q → ZMod (Q α))
  refine cardKer _ fun c => ⟨Pi.single α c, by simp⟩

def zMod_48 {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : InjectiveElimCondition Pl rInProof_4 σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (X' : Box (e.matrixInProof_10 a Q)) :
    ZMod (Q (e.lo π)) :=
  ((e.boxInProof_2 a X' π : ℕ) : ZMod (Q (e.lo π)))

theorem zMod_44 {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : InjectiveElimCondition Pl rInProof_4 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrixInProof_10 a Q α)] (ha : e.SignIdentityWittVectorCondition a Q) (π : Pl) : SubmoduleCondition_3 (zMod_48 e (Q := Q) a π) := by
  classical
  have : NeZero a := ⟨by have := ha.1; omega⟩
  have hlo : e.matrixInProof_10 a Q (e.lo π) = Q (e.lo π) / a := by simp [InjectiveElimCondition.matrixInProof_10, InjectiveElimCondition.lo]
  have hupImpl : e.matrixInProof_10 a Q (e.up π) = a * Q (e.up π) := by simp [InjectiveElimCondition.matrixInProof_10, InjectiveElimCondition.up]
  have hNeInProof : e.lo π ≠ e.up π := by simp [InjectiveElimCondition.up, InjectiveElimCondition.lo]
  have hdvd : a ∣ e.matrixInProof_10 a Q (e.up π) := hupImpl ▸ dvd_mul_right a _
  let h : Box (e.matrixInProof_10 a Q) →+ ZMod (e.matrixInProof_10 a Q (e.lo π)) × ZMod a :=
    (Pi.evalAddMonoidHom (fun β => ZMod (e.matrixInProof_10 a Q β)) (e.lo π)).prod
      ((ZMod.castHom hdvd (ZMod a)).toAddMonoidHom.comp
        (Pi.evalAddMonoidHom (fun β => ZMod (e.matrixInProof_10 a Q β)) (e.up π)))
  have hs : Function.Surjective h := by
    rintro ⟨x, r⟩
    refine ⟨Pi.single (e.lo π) x + Pi.single (e.up π) ((r.val : ℕ) : ZMod (e.matrixInProof_10 a Q (e.up π))), ?_⟩
    simp [h, hNeInProof, hNeInProof.symm]
  let g0Impl : ZMod (e.matrixInProof_10 a Q (e.lo π)) × ZMod a → ZMod (Q (e.lo π)) :=
    fun p => ((a * p.1.val + p.2.val : ℕ) : ZMod (Q (e.lo π)))
  have hQ : Q (e.lo π) / a * a = Q (e.lo π) := Nat.div_mul_cancel (ha.2 π)
  have hinj : Function.Injective g0Impl := by
    rintro ⟨x, r⟩ ⟨x', r'⟩ hxy
    have hx : x.val < Q (e.lo π) / a := hlo ▸ ZMod.val_lt x
    have hx' : x'.val < Q (e.lo π) / a := hlo ▸ ZMod.val_lt x'
    have hr : r.val < a := ZMod.val_lt r
    have hr' : r'.val < a := ZMod.val_lt r'
    have hb : ∀ (u v : ℕ), u < Q (e.lo π) / a → v < a → a * u + v < Q (e.lo π) := by
      intro u v hu hvImpl
      calc a * u + v < a * (u + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ a * (Q (e.lo π) / a) := Nat.mul_le_mul_left _ hu
        _ = Q (e.lo π) := by rw [Nat.mul_comm]; exact hQ
    have h1 := congrArg ZMod.val hxy
    simp only [g0Impl, ZMod.val_natCast, Nat.mod_eq_of_lt (hb _ _ hx hr),
      Nat.mod_eq_of_lt (hb _ _ hx' hr')] at h1
    have e2 : r.val = r'.val := by
      have := congrArg (· % a) h1
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using this
    have e1 : x.val = x'.val := by
      have ha0 : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
      have := congrArg (· / a) h1
      simpa [Nat.mul_add_div ha0, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr'] using this
    exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)
  have hcard : Fintype.card (ZMod (e.matrixInProof_10 a Q (e.lo π)) × ZMod a) = Fintype.card (ZMod (Q (e.lo π))) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, hlo, hQ]
  have hbij : Function.Bijective g0Impl := (Fintype.bijective_iff_injective_and_card g0Impl).2 ⟨hinj, hcard⟩
  have hfunImpl : zMod_48 e (Q := Q) a π = Equiv.ofBijective g0Impl hbij ∘ h := by
    funext X
    simp only [zMod_48, InjectiveElimCondition.boxInProof_2, Function.comp_apply, Equiv.ofBijective_apply, g0Impl, h,
      AddMonoidHom.prod_apply, AddMonoidHom.coe_comp, Pi.evalAddMonoidHom_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [hfunImpl]
  exact cardCardCongr_2 (cardKer h hs) _

def famBox_6 {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4] (e : InjectiveElimCondition Pl rInProof_4 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrixInProof_10 a Q α)] (ha : e.SignIdentityWittVectorCondition a Q) (J' : ∀ α, FamImpl w (ZMod (e.matrixInProof_10 a Q α)))
    (famZMod_32 : ∀ π, FamImpl w (ZMod (Q (e.lo π)))) : FamImpl w (Box (e.matrixInProof_10 a Q)) :=
  add (sumLeMul_3 fun π => add (comapSubmodule (proj (e.up π)) (projInProof_2 _) (J' (e.up π)))
      (comapSubmodule (zMod_48 e a π) (zMod_44 e ha π) (famZMod_32 π)))
    (sumLeMul_3 fun i => comapSubmodule (proj (e (Sum.inr i))) (projInProof_2 _) (J' (e (Sum.inr i))))

open Classical in
def SubmoduleZModCondition_29 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) {k : ℕ} (ν : Fin k → ℤ) (a : ℕ) (wi : ℤ) (t : ℝ≥0)
    (sU linearMapFstAdd X Y : ℕ → ℝ → ℝ≥0) (δ₀ : ℝ) : Prop :=
  sc.ω.EvalGtNcardCondition (1 / 8) (fun P =>
    ∀ E₁ E₂ : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (pairVariables E₁ E₂) →
      (Function.Injective fun v => ((ν v : ℤ) : AlgebraicClosureZMod P)) → ((a : ℕ) : AlgebraicClosureZMod P) ≠ 0 →
      (∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : AlgebraicClosureZMod P) ≠ 0) →
      ∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F,
        (∀ v, z (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) =
          t • (w.coneImpl P sc.n sU (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
            w.coneImpl P sc.n linearMapFstAdd E₂)) →
        dist (((k : ℝ≥0) * t)⁻¹ • frobeniusLimit (P : ℕ)
            (Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) z
            ((((wi : ℤ) : AlgebraicClosureZMod P) + ((a : ℕ) : AlgebraicClosureZMod P)⁻¹ : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)))
          (w.coneImpl P sc.n X (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
              (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.coneImpl P sc.n Y E₂) ≤ δ₀)

end ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory
