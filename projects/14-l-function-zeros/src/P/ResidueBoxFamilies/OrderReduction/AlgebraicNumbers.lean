module

public import P.ResidueBoxFamilies.OrderReduction.BoxEvalAddMonoidHom
public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard
public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.BoxTileEstimates.TiledBoxFamilies.SpanIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BlocksBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory

abbrev EmptyCarrier : Type := (Unit × Fin 2) ⊕ Empty

def e₂ : InjectiveElimCondition Unit Empty EmptyCarrier := Equiv.refl _

section Blocks

variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4]
  [DecidableEq rInProof_4] (e : InjectiveElimCondition Pl rInProof_4 σ)

def inj (π : Pl) (α : EmptyCarrier) : σ :=
  e (Sum.elim (fun p : Unit × Fin 2 => (Sum.inl (π, p.2) : (Pl × Fin 2) ⊕ rInProof_4)) (fun x : Empty => x.elim) α)

abbrev AlgebraicNumbersImpl (Q : σ → ℕ) (π : Pl) : EmptyCarrier → ℕ := fun α => Q (inj e π α)

theorem matrixIdentity_52 (Q : σ → ℕ) (a : ℕ) (π : Pl) (α : EmptyCarrier) :
    e.matrixInProof_10 a Q (inj e π α) = e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π) α := by
  rcases α with ⟨u, i⟩ | x
  · simp [InjectiveElimCondition.matrixInProof_10, inj, e₂, AlgebraicNumbersImpl]
  · exact x.elim

instance instNeZeroMatrix (Q : σ → ℕ) (a : ℕ) [∀ α, NeZero (e.matrixInProof_10 a Q α)] (π : Pl) (α : EmptyCarrier) :
    NeZero (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π) α) :=
  ⟨by rw [← matrixIdentity_52]; exact NeZero.ne _⟩

def FamElimInrDepNilData (Q : σ → ℕ) : Pl ⊕ rInProof_4 → Type :=
  Sum.elim (fun π => Box (AlgebraicNumbersImpl e Q π)) (fun i => ZMod (Q (e (Sum.inr i))))

def elimBox_2 (a : ℕ) (Q : σ → ℕ) : Pl ⊕ rInProof_4 → Type :=
  Sum.elim (fun π => Box (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π))) (fun i => ZMod (e.matrixInProof_10 a Q (e (Sum.inr i))))

instance instFintypeInProof_4 (Q : σ → ℕ) [∀ α, NeZero (Q α)] : ∀ β, Fintype (FamElimInrDepNilData e Q β)
  | .inl _ => inferInstanceAs (Fintype (Box _))
  | .inr _ => inferInstanceAs (Fintype (ZMod _))

instance instElimBox (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.matrixInProof_10 a Q α)] : ∀ β, Fintype (elimBox_2 e a Q β)
  | .inl _ => inferInstanceAs (Fintype (Box _))
  | .inr _ => inferInstanceAs (Fintype (ZMod _))

def mulMembership (Q : σ → ℕ) (X : Box Q) : ∀ β, FamElimInrDepNilData e Q β
  | .inl π => fun α => X (inj e π α)
  | .inr i => X (e (Sum.inr i))

def boxInProof_30 (Q : σ → ℕ) (Z : ∀ β, FamElimInrDepNilData e Q β) : Box Q := fun α =>
  match e.symm α with
  | .inl (π, i) => (((Z (.inl π) : Box (AlgebraicNumbersImpl e Q π)) (.inl ((), i))).val : ZMod (Q α))
  | .inr i => ((Z (.inr i) : ZMod (Q (e (Sum.inr i)))).val : ZMod (Q α))

def boxInProof_13 (Q : σ → ℕ) [∀ α, NeZero (Q α)] : Box Q ≃ ∀ β, FamElimInrDepNilData e Q β where
  toFun := mulMembership e Q
  invFun := boxInProof_30 e Q
  left_inv := by
    intro X
    funext α
    obtain ⟨p, rfl⟩ := e.surjective α
    rcases p with ⟨π, i⟩ | i
    · simp only [boxInProof_30, mulMembership, inj, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
    · simp only [boxInProof_30, mulMembership, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
  right_inv := by
    intro Z
    funext β
    rcases β with π | i
    · funext α
      rcases α with ⟨⟨⟩, i⟩ | x
      · simp only [boxInProof_30, mulMembership, inj, Sum.elim_inl, Equiv.symm_apply_apply]
        exact ZMod.natCast_zmod_val (Z (Sum.inl π) (Sum.inl ((), i)) : ZMod (Q (e (Sum.inl (π, i)))))
      · exact x.elim
    · simp only [boxInProof_30, mulMembership, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val (Z (Sum.inr i) : ZMod (Q (e (Sum.inr i))))

theorem zModIdentity_354 {n m : ℕ} (h : n = m) (x : ZMod n) : ((x.val : ZMod m)).val = x.val := by
  subst h
  rw [ZMod.val_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    exact Nat.mod_eq_of_lt (ZMod.val_lt x)

def elimBox (a : ℕ) (Q : σ → ℕ) (X' : Box (e.matrixInProof_10 a Q)) : ∀ β, elimBox_2 e a Q β
  | .inl π => fun α => ((X' (inj e π α)).val : ZMod (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π) α))
  | .inr i => X' (e (Sum.inr i))

def boxMatrix_3 (a : ℕ) (Q : σ → ℕ) (Z : ∀ β, elimBox_2 e a Q β) : Box (e.matrixInProof_10 a Q) := fun α =>
  match e.symm α with
  | .inl (π, i) => (((Z (.inl π) : Box (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π))) (.inl ((), i))).val : ZMod (e.matrixInProof_10 a Q α))
  | .inr i => ((Z (.inr i) : ZMod (e.matrixInProof_10 a Q (e (Sum.inr i)))).val : ZMod (e.matrixInProof_10 a Q α))

def boxMatrix (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.matrixInProof_10 a Q α)] : Box (e.matrixInProof_10 a Q) ≃ ∀ β, elimBox_2 e a Q β where
  toFun := elimBox e a Q
  invFun := boxMatrix_3 e a Q
  left_inv := by
    intro X
    funext α
    obtain ⟨p, rfl⟩ := e.surjective α
    rcases p with ⟨π, i⟩ | i
    · simp only [boxMatrix_3, elimBox, Equiv.symm_apply_apply]
      rw [zModIdentity_354 (matrixIdentity_52 e Q a π (Sum.inl ((), i)))]
      exact ZMod.natCast_zmod_val _
    · simp only [boxMatrix_3, elimBox, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
  right_inv := by
    intro Z
    funext β
    rcases β with π | i
    · funext α
      rcases α with ⟨⟨⟩, i⟩ | x
      · have h := zModIdentity_354 (matrixIdentity_52 e Q a π (Sum.inl ((), i))).symm
          (Z (Sum.inl π) (Sum.inl ((), i)) : ZMod (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π) (Sum.inl ((), i))))
        show ((boxMatrix_3 e a Q Z (e (Sum.inl (π, i)))).val : ZMod (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π) (Sum.inl ((), i)))) = _
        simp only [boxMatrix_3, Equiv.symm_apply_apply]
        erw [h]
        exact ZMod.natCast_zmod_val _
      · exact x.elim
    · simp only [boxMatrix_3, elimBox, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val (Z (Sum.inr i) : ZMod (e.matrixInProof_10 a Q (e (Sum.inr i))))

theorem algebraicNumbers_8 {Q : σ → ℕ} {a : ℕ} (ha : e.SignIdentityWittVectorCondition a Q) (π : Pl) : e₂.SignIdentityWittVectorCondition a (AlgebraicNumbersImpl e Q π) := by
  exact ⟨ha.1, fun _ => ha.2 π⟩

theorem mulMembershipIdentity_6 (Q : σ → ℕ) (v : ℤ) (X : Box Q) (π : Pl) :
    mulMembership e Q (e.mvPolynomialDvdAeval v X) (.inl π) = e₂.mvPolynomialDvdAeval v (mulMembership e Q X (.inl π) : Box (AlgebraicNumbersImpl e Q π)) := by
  funext α
  rcases α with ⟨⟨⟩, i⟩ | x
  · show e.boxInProof_10 v X (e (Sum.inl (π, i))) = e₂.boxInProof_10 v (mulMembership e Q X (Sum.inl π)) (Sum.inl ((), i))
    simp only [InjectiveElimCondition.boxInProof_10, Equiv.symm_apply_apply, e₂, Equiv.refl_symm, Equiv.refl_apply]
    rfl
  · exact x.elim

theorem mulMembershipIdentity_3 (Q : σ → ℕ) (v : ℤ) (X : Box Q) (i : rInProof_4) :
    mulMembership e Q (e.mvPolynomialDvdAeval v X) (.inr i) = mulMembership e Q X (.inr i) := by
  show e.boxInProof_10 v X (e (Sum.inr i)) = X (e (Sum.inr i))
  simp only [InjectiveElimCondition.boxInProof_10, Equiv.symm_apply_apply]

theorem elimBoxEqInj (a : ℕ) (Q : σ → ℕ) (X' : Box (e.matrixInProof_10 a Q)) (π : Pl) (α : EmptyCarrier) :
    ((elimBox e a Q X' (.inl π) : Box (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π))) α).val = (X' (inj e π α)).val :=
  zModIdentity_354 (matrixIdentity_52 e Q a π α) _

theorem elimBoxIdentity (a : ℕ) (Q : σ → ℕ) (X' : Box (e.matrixInProof_10 a Q)) (π : Pl) :
    e₂.boxInProof_2 a (elimBox e a Q X' (.inl π) : Box (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π))) () = e.boxInProof_2 a X' π := by
  unfold InjectiveElimCondition.boxInProof_2
  rw [elimBoxEqInj, elimBoxEqInj]
  rfl

theorem elimBoxIdentity_2 (a : ℕ) (Q : σ → ℕ) (wi : ℤ) (X' : Box (e.matrixInProof_10 a Q)) (π : Pl) :
    e₂.boxInProof_8 a wi (elimBox e a Q X' (.inl π) : Box (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π))) () = e.boxInProof_8 a wi X' π := by
  unfold InjectiveElimCondition.boxInProof_8
  rw [elimBoxIdentity, elimBoxEqInj, elimBoxEqInj]
  rfl

theorem mulMembershipEqElimBox_2 (Q : σ → ℕ) [∀ α, NeZero (Q α)] (a : ℕ) (wi : ℤ) (X' : Box (e.matrixInProof_10 a Q)) (π : Pl) :
    mulMembership e Q (e.ex a wi X') (.inl π) = e₂.ex a wi (elimBox e a Q X' (.inl π) : Box (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π))) := by
  funext α
  rcases α with ⟨⟨⟩, i⟩ | x
  · show e.ex a wi X' (e (Sum.inl (π, i))) = e₂.ex a wi (elimBox e a Q X' (Sum.inl π)) (Sum.inl ((), i))
    have hs : e₂.symm (Sum.inl ((), i)) = Sum.inl ((), i) := rfl
    simp only [InjectiveElimCondition.ex, Equiv.symm_apply_apply, hs]
    rw [elimBoxIdentity_2, elimBoxIdentity]
    rfl
  · exact x.elim

theorem mulMembershipEqElimBox (Q : σ → ℕ) (a : ℕ) (wi : ℤ) (X' : Box (e.matrixInProof_10 a Q)) (i : rInProof_4) :
    mulMembership e Q (e.ex a wi X') (.inr i) =
      (((elimBox e a Q X' (.inr i) : ZMod (e.matrixInProof_10 a Q (e (Sum.inr i))))).val : ZMod (Q (e (Sum.inr i)))) := by
  show e.ex a wi X' (e (Sum.inr i)) = _
  simp only [InjectiveElimCondition.ex, Equiv.symm_apply_apply]
  rfl

end Blocks

end ArtinLSeries.BlocksBoxTheory
