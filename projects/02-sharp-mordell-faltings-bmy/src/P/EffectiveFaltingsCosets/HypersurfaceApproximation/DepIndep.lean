module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace AlgebraMapCondition_3
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem boundedDegreeRename {g : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (h : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using h.2

private theorem boundedDegreeMvPolynomial {g : ℕ} {σ : Type} (i : σ) (hg : 1 ≤ g) : Bounded g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [support_X]; simp [Nat.one_le_two_pow]⟩

private theorem boundedDegreeMvPolynomial_2 {g : ℕ} {σ : Type} : Bounded g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

private theorem boundedDegree_137 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem bStrictBound {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega : b < b + 2) ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem bLePow {G : ℕ → ℕ} (hG : ValuationCondition G) : ∀ n b, n + b ≤ G^[n] b
  | 0, b => by simp
  | n + 1, b => by
    rw [Function.iterate_succ_apply]
    have := bLePow hG n (G b)
    have := bStrictBound hG b
    omega

private theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {n m : ℕ} (h : n ≤ m) (b : ℕ) : G^[n] b ≤ G^[m] b :=
  Function.monotone_iterate_of_id_le (fun x => (bStrictBound hG x).le) h b

private theorem powBoundInProof_38 {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') {n : ℕ} (hn : n ≤ 99) (b : ℕ) :
    G^[n] b ≤ G' b := by
  have h := hJImpl.2 b
  rw [Function.iterate_one] at h
  refine le_trans (powBoundInProof_6 hJImpl.1 ?_ b) h
  have := bLePow hJImpl.1 99 b
  omega

private theorem aevalIdentity_244 {γ k K : Type} [Field k] [Field K] [Algebra k K] {c : γ → k} {r : ℕ}
    (x : Fin (r + 1) → K) (q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) :
    aeval x (aeval (Sum.elim (fun j => C (c j)) X) q) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.DerivDerivationVolumeMinorData o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem algOfSize {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, boundedDegree_137 h hb, he⟩

def depIndep (hΦ : Φ.GenCardCondition g c U T) : FieldCharZeroCharZeroQuotData where
  K := K
  τ := U ⊕ T
  y := depInProof_14 c U ξ T
  indep := hΦ.2.2.2.2.1

theorem algOfSizeDep (hΦ : Φ.GenCardCondition g c U T) (j : γ) :
    AlgOfSize g (depInProof_14 c U ξ T) (algebraMap k K (c j)) := by
  obtain ⟨H, h0, hb, he⟩ := hΦ.2.2.2.2.2.1 j
  have hf : Function.Injective (Option.map (Sum.inl : U → U ⊕ T)) := Option.map_injective Sum.inl_injective
  refine ⟨rename (Option.map Sum.inl) H, fun h => h0 (rename_injective _ hf (by simpa using h)),
    boundedDegreeRename hf hb, ?_⟩
  have hc : (fun o : Option (U ⊕ T) => o.elim (algebraMap k K (c j)) (depInProof_14 c U ξ T)) ∘ Option.map Sum.inl =
      algebraMap k K ∘ fun o : Option U => o.elim (c j) fun j : U => c j := by
    funext o; cases o <;> rfl
  rw [aeval_rename, hc, aeval_algebraMap_apply, he, map_zero]

theorem algOfSizeDep_2 {G : ℕ → ℕ} (hT : BallEtaleSizedIteratesData G) (hΦ : Φ.GenCardCondition g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (l : Fin (r + 1)) : AlgOfSize (G g) (depInProof_14 c U ξ T) (ξ l / ξ b) := by
  have hg : 1 ≤ g := by have := hΦ.2.1; omega
  have hq : QuotOfSize g ξ (ξ l / ξ b) :=
    ⟨X l, X b, boundedDegreeMvPolynomial l hg, boundedDegreeMvPolynomial b hg, by rw [aeval_X]; exact hb, by rw [aeval_X, aeval_X, mul_div_cancel₀ _ hb]⟩
  exact (hT.1.2.1 (depIndep hΦ) g (Fin (r + 1))).1 ξ (ξ l / ξ b) (fun l => (hΦ.2.2.2.2.2.2 l).1) hq

theorem algOfSizeAeval {G : ℕ → ℕ} (hT : BallEtaleSizedIteratesData G) (hG : ValuationCondition G) (hΦ : Φ.GenCardCondition g c U T) {b : Fin (r + 1)}
    (hb : ξ b ≠ 0) {p : MvPolynomial (Fin (r + 1)) k} (hp : MvPolynomialBoundedDegreeCondition_7 g c p) :
    AlgOfSize (G (G g)) (depInProof_14 c U ξ T) (aeval (fun l => ξ l / ξ b) p) := by
  obtain ⟨q, hq, rfl⟩ := hp
  have hle : g ≤ G g := (bStrictBound hG g).le
  rw [aevalIdentity_244]
  set w : γ ⊕ Fin (r + 1) → K := Sum.elim (fun j => algebraMap k K (c j)) fun l => ξ l / ξ b
  have hw : QuotOfSize (G g) w (aeval w q) :=
    ⟨q, 1, boundedDegree_137 hle hq, boundedDegreeMvPolynomial_2, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul]⟩
  refine (hT.1.2.1 (depIndep hΦ) (G g) (γ ⊕ Fin (r + 1))).1 w _ ?_ hw
  rintro (j | l)
  · exact algOfSize hle (algOfSizeDep hΦ j)
  · exact algOfSizeDep_2 hT hΦ hb l

theorem powBoundLe_2 {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  powBoundInProof_38 hJImpl (n := 2) (by omega) g

theorem powLeSize {G G' G'' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (hJ' : ClosedConditionDimCondition 1 G' G'') (g : ℕ) :
    G'^[9] g ≤ G'' g ∧ G (G'^[9] g) ≤ G'' g := by
  refine ⟨powBoundInProof_38 hJ' (by omega) g, le_trans ?_ (powBoundInProof_38 hJ' (n := 10) (by omega) g)⟩
  rw [Function.iterate_succ_apply']
  exact (powBoundInProof_38 hJImpl (n := 1) (by omega) _)

end AlgebraMapCondition_3
end Corollaries.LogCotangent
