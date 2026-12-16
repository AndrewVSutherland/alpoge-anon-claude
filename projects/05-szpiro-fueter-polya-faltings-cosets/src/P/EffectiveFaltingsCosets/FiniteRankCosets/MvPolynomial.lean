module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomial2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm

namespace PointConditionCondition_4
variable {G : ℕ → ℕ}

theorem algOfSizeOfDigitsFin {τ K : Type} [CommRing K] (y : τ → K) (t : τ) : AlgOfSize 2 y (y t) := by
  have hNeInProof : (X none - X (some t) : MvPolynomial (Option τ) ℤ) ≠ 0 :=
    sub_ne_zero.2 fun h => Option.some_ne_none t (X_injective h).symm
  have hb : Bounded 2 (X none - X (some t) : MvPolynomial (Option τ) ℤ) := (boundedDegreeMvPolynomial none).intermediateFieldGt (boundedDegreeMvPolynomial (some t))
  have ha : aeval (fun o : Option τ => o.elim (y t) y) (X none - X (some t) : MvPolynomial (Option τ) ℤ) = 0 := by
    rw [map_sub, aeval_X, aeval_X]
    exact sub_self _
  exact ⟨_, hNeInProof, hb, ha⟩

theorem aevalEqEval_3 {σ K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') (v : σ → K)
    (H : MvPolynomial σ ℤ) : f (aeval v H) = aeval (fun s => f (v s)) H := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left,
    RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ K')]
  rfl

theorem algOfSizeGtAlgebraMap {τ τ' K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') {w : τ → K} {y : τ' → K'}
    (j : τ → τ') (hj : Function.Injective j) (hy : ∀ t, y (j t) = f (w t)) {g : ℕ} {x : K}
    (h : AlgOfSize g w x) : AlgOfSize g y (f x) := by
  obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := h
  have h1 : rename (Option.map j) H ≠ 0 := fun h0 =>
    hH0 (rename_injective _ (Option.map_injective hj) (h0.trans (map_zero _).symm))
  have e : ((fun o : Option τ' => o.elim (f x) y) ∘ Option.map j) = fun o => f (o.elim x w) := by
    funext o
    cases o
    · rfl
    · exact hy _
  have h2 : aeval (fun o : Option τ' => o.elim (f x) y) (rename (Option.map j) H) = 0 := by
    rw [aeval_rename, e, ← aevalEqEval_3, cardFinset, map_zero]
  exact ⟨_, h1, boundedDegree_138.rename _, h2⟩

theorem algOfSizeDep {τ k K : Type} [Field k] [CommRing K] [Algebra k K] (y : τ → K) {θ : k} {g : ℕ}
    {μ : MvPolynomial Unit ℤ} (hμ0 : μ ≠ 0) (arithmeticEffectiveForm_60 : Bounded g μ) (hAevalGt_4 : aeval (fun _ => θ) μ = 0) :
    AlgOfSize g y (algebraMap k K θ) := by
  have h1 : rename (fun _ : Unit => (none : Option τ)) μ ≠ 0 := fun h0 =>
    hμ0 (rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm))
  have h2 : aeval (fun o : Option τ => o.elim (algebraMap k K θ) y) (rename (fun _ : Unit => (none : Option τ)) μ) = 0 := by
    rw [aeval_rename]
    exact (aevalEqEval_3 (algebraMap k K) (fun _ => θ) μ).symm.trans (by rw [hAevalGt_4, map_zero])
  exact ⟨_, h1, arithmeticEffectiveForm_60.rename _, h2⟩

theorem aevalIdentity_37 {σ k K : Type} [Field k] [CommRing K] [Algebra k K] (θ : k) (v : σ → K)
    (q : MvPolynomial (Option σ) ℤ) :
    aeval v (aeval (fun o : Option σ => o.elim (C θ) X) q) = aeval (fun o => o.elim (algebraMap k K θ) v) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem monotoneGtPow (hG : ValuationCondition G) (g : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] g ≤ G^[j] g :=
  NumberFieldFinrankCondition_48.powBoundInProof_6 hG g h

theorem addBound_165 (hG : ValuationCondition G) (c : ℕ) : 3 * c + 4 ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 c]

theorem finsuppLeCard (hG : ValuationCondition G) (g m : ℕ) (hm : m ≤ 2 * g + 1) :
    (2 ^ (g + 1) + 1) ^ ((g + 1) ^ m) ≤ G^[3] g := by
  have hgg : g < G g := NumberFieldFinrankCondition_48.bStrictBound hG g
  have liftInProof_38 : G g < G (G g) := NumberFieldFinrankCondition_48.bStrictBound hG _
  have h1 : 2 ^ (g + 1) + 1 ≤ G g := by
    have h2 : 2 ^ (g + 1) ≤ (g + 2) ^ (g + 1) := Nat.pow_le_pow_left (by omega) _
    have h3 : (g + 2) ^ (g + 1) < (g + 2) ^ (g + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    have := hG.2 g
    omega
  have h2 : (g + 1) ^ m ≤ G (G g) := by
    have h4 : 2 * g + 1 ≤ G g := by have := addBound_165 hG g; omega
    calc (g + 1) ^ m ≤ (2 * g + 3) ^ (2 * g + 3) :=
          (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (2 * g + 1) := hG.2 _
      _ ≤ G (G g) := hG.1 h4
  calc (2 ^ (g + 1) + 1) ^ ((g + 1) ^ m) ≤ G g ^ G (G g) :=
        (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) h2)
    _ ≤ (G (G g) + 2) ^ (G (G g) + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G (G g)) := hG.2 _

open Classical in
def mvPolynomialInProof_584 (S : UltrafilterTendstoTendstoCharZero) : Finset (MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :=
  Finset.univ.image fun p : Fin S.G.n × Fin (S.r + 1) => S.G.law p.1 p.2

open Classical in
theorem lawMemMvPolynomial (S : UltrafilterTendstoTendstoCharZero) (j : Fin S.G.n) (l : Fin (S.r + 1)) : S.G.law j l ∈ mvPolynomialInProof_584 S :=
  Finset.mem_image.2 ⟨(j, l), Finset.mem_univ _, rfl⟩

theorem mvPolynomialLePow_18 (hG : ValuationCondition G) (S : UltrafilterTendstoTendstoCharZero) {g : ℕ} {θ : S.k} (hL : S.G.ArithmeticEffectiveFormCondition_3 g θ)
    (hr : S.r + 1 ≤ g) : (mvPolynomialInProof_584 S).card ≤ G^[3] g := by
  classical
  obtain ⟨s, hs, hcard⟩ := cardBound_165 (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) g
  have hsub : mvPolynomialInProof_584 S ⊆ s.image fun q => aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q := by
    intro d hd
    obtain ⟨⟨j, l⟩, -, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨q, hq, e⟩ := hL j l
    exact Finset.mem_image.2 ⟨q, hs q hq, e⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hcard.trans (finsuppLeCard hG g _ ?_)))
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  omega

theorem powIdentity_210 (n g : ℕ) : G (G^[n] g) = G^[n + 1] g := (Function.iterate_succ_apply' G n g).symm

theorem famMvPolynomial (hframesInProof : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) (S : UltrafilterTendstoTendstoCharZero) {g : ℕ} {θ : S.k} (hL : S.G.ArithmeticEffectiveFormCondition_3 g θ)
    (hr : S.r + 1 ≤ g) (E : FieldCharZeroCharZeroQuotData) [Algebra S.k E.K] (hτ : Fintype.card E.τ ≤ G g) {X₀ Y₀ : Fin (S.r + 1) → E.K}
    (hθ : AlgOfSize g E.y (algebraMap S.k E.K θ)) (hX : ∀ l, AlgOfSize (G^[4] g) E.y (X₀ l))
    (hY : ∀ l, AlgOfSize (G^[4] g) E.y (Y₀ l)) (b b' : Fin (S.r + 1)) {d₀ : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hd₀ : d₀ ∈ mvPolynomialInProof_584 S) :
    E.FamImpl (G^[8] g) (rangeEqTop S θ (mvPolynomialInProof_584 S) X₀ Y₀ b b' (aeval (Sum.elim X₀ Y₀) d₀)) ∧
      AlgOfSize (G^[8] g) E.y (aeval (Sum.elim X₀ Y₀) d₀)⁻¹ := by
  classical
  have hA := hframesInProof.algOfSizeNatAbs
  have hDerivativeIdentity_2 : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => monotoneGtPow hG g h
  have hPowBound_78 : g ≤ G^[4] g := le_trans (by omega) (NumberFieldFinrankCondition_48.addLeMax hG g 4)
  have hPowEqMatrix : ∀ d ∈ mvPolynomialInProof_584 S, AlgOfSize (G^[5] g) E.y (aeval (Sum.elim X₀ Y₀) d) := by
    intro d hd
    obtain ⟨⟨j, l⟩, -, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨q, hq, e⟩ := hL j l
    rw [← e, aevalIdentity_37]
    have hw : ∀ o, AlgOfSize (G^[4] g) E.y
        ((fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (algebraMap S.k E.K θ) (Sum.elim X₀ Y₀)) o) := by
      rintro (_ | (l | l))
      · exact hθ.mono hPowBound_78
      · exact hX l
      · exact hY l
    have := (hframesInProof.mvPolynomialDistinct E (G^[4] g) (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)))).1 _
      (aeval (fun o => o.elim (algebraMap S.k E.K θ) (Sum.elim X₀ Y₀)) q) hw
      ⟨q, 1, hq.mono hPowBound_78, boundedDegreeMvPolynomial_2 _, by simp, by simp⟩
    rwa [powIdentity_210 (G := G)] at this
  have hinv : AlgOfSize (G^[6] g) E.y (aeval (Sum.elim X₀ Y₀) d₀)⁻¹ := by
    have := SizeCalculus.AlgOfSizeNatAbsCondition.fderivIdentity hA (hPowEqMatrix d₀ hd₀)
    rwa [powIdentity_210 (G := G)] at this
  have hcard : (mvPolynomialInProof_584 S).card ≤ G^[3] g := mvPolynomialLePow_18 hG S hL hr
  have ltTransPolynomialIdentityLt : 3 * G^[3] g + 4 ≤ G^[4] g := by
    have := addBound_165 hG (G^[3] g)
    rwa [powIdentity_210 (G := G)] at this
  have hg3 : g ≤ G^[3] g := le_trans (by omega) (NumberFieldFinrankCondition_48.addLeMax hG g 3)
  refine ⟨⟨hτ.trans (hDerivativeIdentity_2 (i := 1) (by omega)), ?_, ?_⟩, hinv.mono (hDerivativeIdentity_2 (by omega))⟩
  · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_coe]
    have := hDerivativeIdentity_2 (i := 4) (j := 8) (by omega)
    omega
  · rintro (_ | _ | l | (_ | _) | d)
    · exact (hPowEqMatrix d₀ hd₀).mono (hDerivativeIdentity_2 (by omega))
    · exact hθ.mono (hPowBound_78.trans (hDerivativeIdentity_2 (by omega)))
    · rcases l with l | l
      · exact (hX l).mono (hDerivativeIdentity_2 (by omega))
      · exact (hY l).mono (hDerivativeIdentity_2 (by omega))
    · have := SizeCalculus.AlgOfSizeNatAbsCondition.fderivIdentity hA (hY b')
      rw [powIdentity_210 (G := G)] at this
      exact this.mono (hDerivativeIdentity_2 (by omega))
    · have := SizeCalculus.AlgOfSizeNatAbsCondition.fderivIdentity hA (hX b)
      rw [powIdentity_210 (G := G)] at this
      exact this.mono (hDerivativeIdentity_2 (by omega))
    · have := (hA E (G^[6] g) _ _ ((hPowEqMatrix d.1 d.2).mono (hDerivativeIdentity_2 (by omega))) hinv).2.1
      rw [powIdentity_210 (G := G)] at this
      simp only [rangeEqTop, div_eq_mul_inv]
      exact this.mono (hDerivativeIdentity_2 (by omega))

end PointConditionCondition_4
end Corollaries.LogCotangent
