import P.SpecialClosureComplexity.HilbertFunctionBounds.TrueMinimal
import P.PureShimuraBounds.CanonicalModels.ValSpan
import P.SpecialClosureComplexity.AdicGaloisRepresentations.DetBound
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraBounds.EffectiveWitnesses.AckAckSuccSucc

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.NumberFieldFullCondition
open PureShimura ValInvImpTheory Matrix
variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} {D : Dt} {R R' a b i j : ℕ}
theorem powBoundInProof_22 (g : submoduleCompletion F) (i x : ℕ) : A (9 * i) x ≤ F^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply', mul_add, add_comm, ← addIdentity_4]; exact (g.le _).trans (g.mono h)
theorem st' (g : submoduleCompletion F) (i k : ℕ) (h : a ≤ A j (F^[i] R)) (l : j + 9 * i ≤ 9 * k := by decide) : a ≤ F^[k] R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show i ≤ k by omega)
  exact h.trans ((monotoneIterateOfIdLeLtAckRightLe (by omega)).trans ((powBoundInProof_22 g m _).trans_eq (Function.iterate_add_apply F m i R).symm))
theorem impOfNatLe_2 {K : Type} [CommRing K] {z : K} (h : IsAlgebraicSubringCondition a z) (l : a ≤ b) : IsAlgebraicSubringCondition b z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (by exact_mod_cast l), h.2.2.2⟩
theorem castLeMatrix (h : mvPowerSeries_3 D a) (l : a ≤ b) : mvPowerSeries_3 D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => impOfNatLe_2 (h.2.2 j) l⟩
theorem ofNatLeNatCastNatAbs (h : mvPowerSeries_3 D R) : ValInvImpTheory.TotalDegreeCondition D R := ⟨h.2.1.1, fun i k m => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i k m))⟩
theorem containsSpecialLinearPowIdentity (g : submoduleCompletion F) (nm : ExplicitInequalitiesImpl F S) {y} (sd : mvPowerSeries_3 D R) (cm : CanonicalModels.subgroupEquiv_3 D R y) : CanonicalModels.expAevalIdentity (A 5 (F R)) ((S.C D).θ 3 y) := by
  have factorialBoundIdentity : ContainsSpecialLinearImpl (F R) := sd.1.trans ((powIdentity_2 le_rfl).trans (g.le R))
  have lv : subringInProof 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩
  have addBound := (nm.nm D 3 R sd lv).r
  have h := nm.grImpl D D 0 y 3 3 R sd sd lv lv (fun _ _ => ⟨Polynomial.X, Polynomial.X_ne_zero, by simpa using le_trans (by decide) sd.1,
    fun i => by
      have : (1 : ℤ) ≤ R := by exact_mod_cast le_trans (by decide) sd.1
      rw [Polynomial.coeff_X]; split_ifs <;> simp [this], by simp⟩) cm.2 ⟨fun x => by simp, ⟨by simp [matrixInProof_4], cm.1.2⟩, fun x _ => by
        simpa [matrixInProof_4] using cm.1.1⟩
  have c0 : contDiffAtEqFderiv ℂ Unit = 0 := Fintype.card_empty
  have c1 : contDiffAtEqFderiv ℂ ((Fin ((S.C D).r 3) → ℂ) × (Fin ((S.C D).r 3) → ℂ)) ≤ A 1 (F R) :=
    (show Fintype.card ((Fin _ × Unit) ⊕ (Fin _ × Unit)) = _ by simp).trans_le (ValInvImpTheory.ad (j := 0) factorialBoundIdentity addBound addBound)
  have c2 : contDiffAtEqFderiv ℂ (Unit × (Fin ((S.C D).r 3) → ℂ) × (Fin ((S.C D).r 3) → ℂ)) ≤ A 1 (F R) :=
    (show Fintype.card (Empty ⊕ (Fin _ × Unit) ⊕ (Fin _ × Unit)) = _ by simp).trans_le (ValInvImpTheory.ad (j := 0) factorialBoundIdentity addBound addBound)
  have d := (K.ForAllDataInProof.mNePolynomial ℂ _ _ _ (factorialBound (j := 1) factorialBoundIdentity) c2 c1).2.2.2.2.2.2 intermediateFieldInProof_2 _ _ (K.ForAllDataInProof.mNePolynomial ℂ _ _ _ (factorialBound (j := 1) factorialBoundIdentity) (c0.trans_le (Nat.zero_le _)) c1).2.2.1
    (fun w a w' a' e => h w a w' a' fun P Q p q => e P Q ⟨powIdentity_2 p.1, fun m => coeffGtLePow (p.2 m) (powIdentity_2 le_rfl)⟩ ⟨powIdentity_2 q.1, fun m => coeffGtLePow (q.2 m) (powIdentity_2 le_rfl)⟩)
  obtain ⟨b, ⟨x, -, s, s', -, s0, e⟩, rtImpl⟩ := (K.ForAllDataInProof.intermediateFieldInProof_10 _ _ _ (factorialBound (j := 1) (factorialBound (j := 1) factorialBoundIdentity)) (c0.trans_le (Nat.zero_le _)) (powIdentity_2 c1) _ d () ()
    (_, _) ⟨D.y₀, mem_connectedComponentIn D.mem, 1, 1, one_ne_zero, one_ne_zero, rfl⟩).1
  have a := K.ForAllDataInProof.algebraicIndependentAlgebraic_2.1 _ _ _ (factorialBound (j := 2) (factorialBound (j := 1) (factorialBound (j := 1) factorialBoundIdentity))) (c0.trans_le (Nat.zero_le _)) (powIdentity_2 (powIdentity_2 c1)) () b (fun j => j.elim) rtImpl
  subst e
  refine ⟨((S.C D).base 3 three_pos dvd_rfl).1.model.ne y cm.1.1, s', s0, fun i => ?_⟩
  have := a (.inr (i, ()))
  simp only [matrixInProof_4, addIdentity_4, Matrix.map_zero _ Rat.cast_zero, zero_mulVec, zero_add] at this
  exact this
theorem factorialInProof_169 (factorialBoundIdentity : ContainsSpecialLinearImpl b) {z : ℂ} (h : IsAlgebraicSubringCondition b z) : W.PowLePowRightOneLeTwoCondition (A 2 b : ℕ) (b.factorial * z) := ⟨(K.ForAllDataInProof.denIsIntegral b z h).2.2.2.2.1, fun σ => by
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (K.ForAllDataInProof.denIsIntegral b _ ((K.ForAllDataInProof.denIsIntegral b z h).2.2.2.1 σ)).1 (Nat.cast_nonneg _)).trans
    (le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  exact_mod_cast evalGtIdentity factorialBoundIdentity (traceEqZero (j := 0) factorialBoundIdentity le_rfl) (ValInvImpTheory.ad (j := 0) (b := 1) factorialBoundIdentity le_rfl (coeffEqSupport factorialBoundIdentity (by decide)))⟩
theorem cardCondition_44 (g : submoduleCompletion F) (nm : ExplicitInequalitiesImpl F S) (sp : CanonicalModels.FiniteDimensionalSubringCondition F) {y} (sd : mvPowerSeries_3 D R) (h : W.submoduleAddSubmonoid D R y) :
    W.CardCondition (A 7 (F^[2] R) : ℕ) ((S.C D).θ 3 y) := by
  obtain ⟨γ, m, c⟩ := (sp D R y sd h).1
  have l := J.idLeG g R
  obtain ⟨-, s, s0, p⟩ := containsSpecialLinearPowIdentity g nm (castLeMatrix sd l) c
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨r, tendstoGtAtTop, e⟩ := (b.sep y h.1.1 _ c.1.1).2 ⟨γ, m, rfl⟩
  refine ⟨b.model.ne y h.1.1, _ * (s * r), mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (A 5 (F (F R))))) (mul_ne_zero s0 tendstoGtAtTop), fun i => ?_⟩
  have := factorialInProof_169 (factorialBound ((sd.1.trans l).trans (J.idLeG g _))) (p i)
  rwa [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc s, ← mul_assoc, addIdentity_4] at this
theorem mulLeftCommMapDiv (g : submoduleCompletion F) (nm : ExplicitInequalitiesImpl F S) (cm : SiegelSetBounds.FiniteDimensionalStarCondition F) : ReplaceNormAddLeOfLeTheory.subalgebraFinrank S (casesZero F) := fun D R b sd lb => by
  obtain ⟨y, m, c⟩ := cm D R _ sd le_rfl
  have l := J.idLeG g R
  have l' := J.idLeG g (F R)
  have factorialBoundIdentity : ContainsSpecialLinearImpl (A 5 (F (F R))) := factorialBound ((sd.1.trans l).trans l')
  obtain ⟨-, s, s0, p⟩ := containsSpecialLinearPowIdentity g nm (castLeMatrix sd l) ⟨⟨m.1, c.2⟩, c.1⟩
  have a : ∀ z ∈ insert ((S.C D).ζ 3) (Set.range fun i => s * (S.C D).θ 3 y i), IsAlgebraicSubringCondition (A 5 (F (F R))) z :=
    Set.forall_mem_insert.2 ⟨impOfNatLe_2 (nm.nm D 3 R sd ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩).ζ (powIdentity_2 l'), Set.forall_mem_range.2 p⟩
  obtain ⟨-, -, ζ, -, i, e, -, f⟩ := K.ForAllDataInProof.detIdentity_2 _ _ factorialBoundIdentity a
  have fd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (insert ((S.C D).ζ 3) (Set.range fun i => s * (S.C D).θ 3 y i))) :=
    e ▸ IntermediateField.adjoin.finiteDimensional i.tower_top
  have u := fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem ((S.C D).ζ 3)
    (Set.mem_range_self (f := fun i => s * (S.C D).θ 3 y i) i))
  refine ⟨y, _, ⟨m.1, fd, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _), fun i j => mul_div_mul_left _ _ s0 ▸ div_mem (u i) (u j)⟩,
    ⟨b.cast_nonneg, _ * s, mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (A 5 (F (F R))))) s0, fun i => ?_⟩,
    (st' g 2 99 ((@f ⟨⟩).1.trans_eq addIdentity_4)).trans lb⟩
  rw [mul_assoc]
  exact ⟨mul_mem (natCast_mem _ _) (u i), (factorialInProof_169 factorialBoundIdentity (p i)).1, fun σ => ((factorialInProof_169 factorialBoundIdentity (p i)).2 σ).trans
    (Real.exp_le_exp.2 (Nat.cast_le.2 ((st' g 2 99 addIdentity_4.le).trans lb)))⟩
end PureShimuraBounds.NumberFieldFullCondition
