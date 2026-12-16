module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LangCondition_2
open AbcStatement NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl

private theorem boundedDegree {σ : Type} {g h : ℕ} {P : MvPolynomial σ ℤ} (hgh : g ≤ h) (hP : Bounded g P) :
    Bounded h P :=
  ⟨hP.1.trans hgh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ} (hgh : g ≤ h)
    (hx : AlgOfSize g y x) : AlgOfSize h y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, boundedDegree hgh hb, hz⟩

theorem famInProof_5 (E : FieldCharZeroCharZeroQuotData) {ι : Type} [Fintype ι] {w : ι → E.K} {g h : ℕ} (hgh : g ≤ h) (hw : E.FamImpl g w) :
    E.FamImpl h w :=
  ⟨hw.1.trans hgh, hw.2.1.trans hgh, fun l => algOfSize hgh (hw.2.2 l)⟩

theorem arithmeticLangCondition {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : PointImpl K F} {e e' : ℕ} (hee : e' ≤ e)
    (hz : AlgOfSizeCondition e y z) : AlgOfSizeCondition e' y z :=
  fun f hf => hz f (algOfSize hee hf)

private theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) hij
  rw [Function.iterate_succ_apply']
  exact mulLePow_3 hG _

private theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) {n : ℕ} (hn : 1 ≤ n) :
    AlgOfSize n y (0 : K) := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hn
  · simp [MvPolynomial.support_X, MvPolynomial.coeff_X, Nat.one_le_two_pow]

theorem famGtAlgOfSize {G : ℕ → ℕ} (hG : ValuationCondition G) (hL : SizeCalculus.AlgOfSizeNatAbsCondition G) (E : FieldCharZeroCharZeroQuotData) (g : ℕ) {α : Type}
    [Fintype α] (a : α → E.K) (ha : E.FamImpl g a) (c : ℚ) (hc : c = g.factorial ∨ c = (g.factorial : ℚ)⁻¹) :
    E.FamImpl (G^[4] g) (fun i => a i * c) ∧ AlgOfSize (G^[4] g) E.y (c : E.K) := by
  have hle : ∀ n, g ≤ G^[n] g := fun n => powBoundInProof_6 hG (Nat.zero_le n) g
  have hfactImpl : g.factorial ≤ G g :=
    calc g.factorial ≤ g ^ g := Nat.factorial_le_pow g
      _ ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have hG1Impl : 1 ≤ G g := (Nat.one_le_pow _ _ (by omega)).trans (hG.2 g)
  obtain ⟨k, hk⟩ : ∃ k : E.K, k = ((g.factorial : ℤ) : E.K) := ⟨_, rfl⟩
  have hk2Impl : AlgOfSize (G^[2] g) E.y k := by
    rw [hk]
    exact (hL E (G g) 0 0 (algOfSize_2 E.y hG1Impl) (algOfSize_2 E.y hG1Impl)).2.2.2.2.2 _
      (by rw [Int.natAbs_natCast]; exact hfactImpl.trans Nat.lt_two_pow_self.le)
  have hai : ∀ n i, AlgOfSize (G^[n] g) E.y (a i) := fun n i => algOfSize (hle n) (ha.2.2 i)
  have hCurIdentity : AlgOfSize (G^[3] g) E.y k⁻¹ := (hL E (G^[2] g) k k hk2Impl hk2Impl).2.2.2.1
  have hcard : Fintype.card E.τ ≤ G^[4] g ∧ Fintype.card α ≤ G^[4] g :=
    ⟨ha.1.trans (hle 4), ha.2.1.trans (hle 4)⟩
  rcases hc with rfl | rfl
  · have hTotalDegreeLePow : (((g.factorial : ℚ)) : E.K) = k := by simp [hk]
    simp only [hTotalDegreeLePow]
    have ltTransPolynomialIdentityLt : G^[3] g ≤ G^[4] g := powBoundInProof_6           hG (by norm_num) g
    have zModCastHom_3 : G^[2] g ≤ G^[4] g := powBoundInProof_6           hG (by norm_num) g
    exact ⟨⟨hcard.1, hcard.2, fun i => algOfSize            ltTransPolynomialIdentityLt
      ((hL E (G^[2] g) (a i) k (hai 2 i) hk2Impl).2.1 : AlgOfSize (G^[3] g) E.y (a i * k))⟩, algOfSize zModCastHom_3 hk2Impl⟩
  · have hTotalDegreeLePow : (((g.factorial : ℚ)⁻¹ : ℚ) : E.K) = k⁻¹ := by simp [hk]
    simp only [hTotalDegreeLePow]
    exact ⟨⟨hcard.1, hcard.2, fun i => (hL E (G^[3] g) (a i) k⁻¹  (hai 3 i) hCurIdentity).2.1⟩,
      algOfSize (powBoundInProof_6 hG (i := 3) (j := 4)                       (by norm_num) g) hCurIdentity⟩

end Arithmetic.CompleteVarieties.LangCondition_2
