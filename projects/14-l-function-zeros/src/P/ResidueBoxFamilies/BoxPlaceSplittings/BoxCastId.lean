module

public import P.ResidueBoxFamilies.OrderReduction.AlgebraicNumbers

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BlocksBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory

section Blocks

variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4]
  [DecidableEq rInProof_4] (e : InjectiveElimCondition Pl rInProof_4 σ)


variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

def famInProof_33 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (F : ∀ α, FamImpl w (ZMod (Q α))) : ∀ β, FamImpl w (FamElimInrDepNilData e Q β)
  | .inl π => FamImpl.productSubmodules fun α => F (inj e π α)
  | .inr i => F (e (Sum.inr i))


theorem spanIdentity_88 {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → FamImpl w Γ) (X : MixedSampleSpace → Γ) :
    (sumLeMul_3 F).Y X = boxSum Finset.univ fun i => (F i).Y X := by
  unfold sumLeMul_3 boxSum
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih]
    rfl

omit [DecidableEq σ] [DecidableEq Pl] [DecidableEq rInProof_4] in
theorem sumEqElim_3 {M : Type} [AddCommMonoid M] (f : σ → M) :
    ∑ α, f α = ∑ β : Pl ⊕ rInProof_4, Sum.elim (fun π => ∑ α₂ : EmptyCarrier, f (inj e π α₂)) (fun i => f (e (Sum.inr i))) β := by
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1

theorem famIdentity_6 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (F : ∀ α, FamImpl w (ZMod (Q α))) (X : MixedSampleSpace → Box Q)
    (hX : IsUniformLocal X) : (FamImpl.productSubmodules F).Y X = (FamImpl.productSubmodules (famInProof_33 e F)).Y fun o => mulMembership e Q (X o) := by
  have hU := (iffCardSubmoduleIndep (E := fun α o => X o α)).mp hX
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hU.2 (x := fun α => (F α).Y fun o => X o α)
    fun α => ⟨matrixCondition_2 ((F α).mean _ (hU.1 α)), (F α).fix _ (hU.1 α)⟩
  have hvImpl : ∀ β, (famInProof_33 e F β).Y (fun o => mulMembership e Q (X o) β) =
      Sum.elim (fun π => boxSum Finset.univ fun α₂ : EmptyCarrier => (F (inj e π α₂)).Y fun o => X o (inj e π α₂))
        (fun i => (F (e (Sum.inr i))).Y fun o => X o (e (Sum.inr i))) β := by
    rintro (π | i) <;> rfl
  show boxSum Finset.univ (fun α => (F α).Y fun o => X o α) =
    boxSum Finset.univ fun β => (famInProof_33 e F β).Y fun o => mulMembership e Q (X o) β
  rw [funext hvImpl]
  refine hK.spanIdentity_28 (fun α _ => hmem α) ?_ ?_
  · rintro (π | i) _
    · exact ZeroFreeHalfPlane.spanMemK hK _ fun α₂ _ => hmem _
    · exact hmem _
  · intro z hz
    rw [sumEqElim_3 e]
    refine Finset.sum_congr rfl ?_
    rintro (π | i) _
    · exact (IndepIsDenseTheory.matrixIdentity_40 hK hz fun α₂ _ => hmem _).symm
    · rfl

def zModMatrix_6 (a : ℕ) (Q : σ → ℕ) (π : Pl) (Y : Box (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π))) : ZMod (e.matrixInProof_10 a Q (e.up π)) :=
  ((Y (.inl ((), 0))).val : ZMod (e.matrixInProof_10 a Q (e.up π)))

def zMod_115 {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) : ZMod m ≃ ZMod n where
  toFun x := (x.val : ZMod n)
  invFun y := (y.val : ZMod m)
  left_inv x := by
    subst h
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
  right_inv y := by
    subst h
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]

theorem cardCardCongr_2 {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {f : Γ → Δ}
    (hf : SubmoduleCondition_3 f) (g : Δ ≃ Δ') : SubmoduleCondition_3 (g ∘ f) := by
  intro c
  have h1 := hf (g.symm c)
  have h2 : Nat.card {x // (g ∘ f) x = c} = Nat.card {x // f x = g.symm c} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [Equiv.eq_symm_apply])
  rw [h2, ← Fintype.card_congr g, h1]

theorem zModInl_5 (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.matrixInProof_10 a Q α)] (π : Pl) :
    SubmoduleCondition_3 (zModMatrix_6 e a Q π) := by
  have h : zModMatrix_6 e a Q π = zMod_115 (matrixIdentity_52 e Q a π (Sum.inl ((), 0))).symm ∘ proj (Sum.inl ((), 0)) := rfl
  rw [h]
  exact cardCardCongr_2 (projInProof_2 _) _

def famInProof_25 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a Q α)] (ha : e.SignIdentityWittVectorCondition a Q)
    (J' : ∀ α, FamImpl w (ZMod (e.matrixInProof_10 a Q α))) (famZMod_32 : ∀ π, FamImpl w (ZMod (Q (e.lo π)))) : ∀ β, FamImpl w (elimBox_2 e a Q β)
  | .inl π => add (comapSubmodule (zModMatrix_6 e a Q π) (zModInl_5 e a Q π) (J' (e.up π)))
      (comapSubmodule (e₂.zMod_139 a) (e₂.zMod_142 (algebraicNumbers_8 e ha π)) (famZMod_32 π))
  | .inr i => J' (e (Sum.inr i))


omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4] [DecidableEq rInProof_4] in
theorem zModEqX_9 {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (x : ZMod n) :
    (((x.val : ZMod m)).val : ZMod n) = x := by
  subst h; simp

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4] [DecidableEq rInProof_4] in
theorem zModEqX_5 {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (x : ZMod n) :
    ((x.val : ZMod m)).val = x.val := by
  subst h; simp

theorem inlIdentity_126 {Q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a Q α)] (π : Pl) (x : Box (e.matrixInProof_10 a Q)) :
    zModMatrix_6 e a Q π (elimBox e a Q x (.inl π)) = x (e.up π) :=
  zModEqX_9 (matrixIdentity_52 e Q a π (.inl ((), 0))) (x (e.up π))

theorem zModIdentity_360 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a Q α)] (π : Pl)
    (x : Box (e.matrixInProof_10 a Q)) :
    e₂.zMod_139 a (elimBox e a Q x (.inl π) : Box (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π))) = zMod_48 e a π x := by
  have h1 : ((elimBox e a Q x (.inl π) : Box (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π))) (e₂.up ())).val = (x (e.up π)).val :=
    zModEqX_5 (matrixIdentity_52 e Q a π (.inl ((), 0))) (x (e.up π))
  have h2 : ((elimBox e a Q x (.inl π) : Box (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π))) (e₂.lo ())).val = (x (e.lo π)).val :=
    zModEqX_5 (matrixIdentity_52 e Q a π (.inl ((), 1))) (x (e.lo π))
  have h3 : e₂.boxInProof_2 a (elimBox e a Q x (.inl π) : Box (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π))) () = e.boxInProof_2 a x π := by
    simp only [InjectiveElimCondition.boxInProof_2, h1, h2]
  show ((e₂.boxInProof_2 a (elimBox e a Q x (.inl π) : Box (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π))) () : ℕ) : ZMod (Q (e.lo π))) = _
  rw [h3]
  rfl

theorem famBoxEqFam {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a Q α)] (ha : e.SignIdentityWittVectorCondition a Q)
    (J' : ∀ α, FamImpl w (ZMod (e.matrixInProof_10 a Q α))) (famZMod_32 : ∀ π, FamImpl w (ZMod (Q (e.lo π)))) (X' : MixedSampleSpace → Box (e.matrixInProof_10 a Q))
    (hX' : IsUniformLocal X') : (famBox_6 e ha J' famZMod_32).Y X' = (FamImpl.productSubmodules (famInProof_25 e ha J' famZMod_32)).Y fun o => elimBox e a Q (X' o) := by
  have hW : IsUniformLocal fun o => elimBox e a Q (X' o) := comapGt (ResidueGeometry.uniqueApplySymmApply (boxMatrix e a Q)) X' hX'
  have hU := (iffCardSubmoduleIndep (E := fun β o => elimBox e a Q (X' o) β)).mp hW
  set x : Pl ⊕ rInProof_4 → w.A.M.F := fun β => (famInProof_25 e ha J' famZMod_32 β).Y fun o => elimBox e a Q (X' o) β with hx
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hU.2 (x := x)
    fun β => ⟨matrixCondition_2 ((famInProof_25 e ha J' famZMod_32 β).mean _ (hU.1 β)), (famInProof_25 e ha J' famZMod_32 β).fix _ (hU.1 β)⟩
  have hplImpl : ∀ π, (add (comapSubmodule (proj (e.up π)) (projInProof_2 _) (J' (e.up π)))
      (comapSubmodule (zMod_48 e a π) (zMod_44 e ha π) (famZMod_32 π))).Y X' = x (.inl π) := by
    intro π
    show (J' (e.up π)).Y (fun o => X' o (e.up π)) ⊞₂ (famZMod_32 π).Y (fun o => zMod_48 e a π (X' o)) =
      (J' (e.up π)).Y (fun o => zModMatrix_6 e a Q π (elimBox e a Q (X' o) (.inl π))) ⊞₂
        (famZMod_32 π).Y (fun o => e₂.zMod_139 a (elimBox e a Q (X' o) (.inl π) : Box (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π))))
    simp only [inlIdentity_126, zModIdentity_360]
  have hA : boxSum Finset.univ (fun π => x (.inl π)) ∈ K := ZeroFreeHalfPlane.spanMemK hK _ fun π _ => hmem _
  have hB : boxSum Finset.univ (fun i => x (.inr i)) ∈ K := ZeroFreeHalfPlane.spanMemK hK _ fun i _ => hmem _
  have h2 := ResidueGeometry.spanIdentity_23 ![boxSum Finset.univ (fun π => x (.inl π)), boxSum Finset.univ (fun i => x (.inr i))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  calc (famBox_6 e ha J' famZMod_32).Y X'
      = boxSum Finset.univ (fun π => x (.inl π)) ⊞₂ boxSum Finset.univ (fun i => x (.inr i)) := by
        show (sumLeMul_3 _).Y X' ⊞₂ (sumLeMul_3 _).Y X' = _
        rw [spanIdentity_88, spanIdentity_88]
        congr 1
        · congr 1
          funext π
          exact hplImpl π
    _ = boxSum Finset.univ x := by
        rw [← h2]
        refine hK.spanIdentity_28 ?_ (fun β _ => hmem β) ?_
        · intro j _
          fin_cases j
          · exact hA
          · exact hB
        · intro z hz
          rw [Fin.sum_univ_two, Fintype.sum_sum_type]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [IndepIsDenseTheory.matrixIdentity_40 hK hz fun π _ => hmem _, IndepIsDenseTheory.matrixIdentity_40 hK hz fun i _ => hmem _]


end Blocks

end ArtinLSeries.BlocksBoxTheory
