import P.ShafarevichVarieties.EffectiveDefinability.EncArr
set_option autoImplicit false

noncomputable section
open EffectiveDefinability.subalgebraInProof_5 MvPolynomial
namespace ProjectiveVarieties.E.NatIffEqNoneOrEqSomeTheory
open Nat.Partrec.Code in
theorem pairIdentity_3 {E : ℕ → ℕ → ℕ} (h : Computable₂ E) : ∃ R : ℕ → ℕ → ℕ, Primrec₂ R ∧ ∀ σ k, (∀ n, R n (σ.pair k) ≠ 0 → R n (σ.pair k) - 1 = E σ k) ∧ ∃ n, R n (σ.pair k) ≠ 0 := by
  obtain ⟨c, e⟩ := exists_code.1 (Partrec.nat_iff.1 (h.comp (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair)).partrec)
  have m : ∀ x σ k, x ∈ c.eval (σ.pair k) ↔ x = E σ k := fun x σ k => by
    rw [e]
    exact Part.mem_some_iff.trans (by simp only [Nat.unpair_pair])
  refine ⟨fun n b => Encodable.encode (evaln n c b), Primrec.encode.comp (primrec_evaln.comp ((Primrec.fst.pair (Primrec.const c)).pair Primrec.snd)), fun σ k => ⟨fun n z => ?_, ?_⟩⟩
  · rcases (evaln n c (σ.pair k)).eq_none_or_eq_some with q | ⟨x, q⟩
    exacts [absurd (congrArg Encodable.encode q) z, (congrArg (Encodable.encode · - 1) q).trans ((m x σ k).1 (evaln_sound q))]
  · obtain ⟨n, q⟩ := evaln_complete.1 ((m _ σ k).2 rfl)
    exact ⟨n, (congrArg Encodable.encode (q : evaln n c (σ.pair k) = some (E σ k))).trans_ne (Nat.succ_ne_zero _)⟩
def logHeightLeFinrank_2 : ℕ → ℕ → ℕ
  | 0, c => c.unpair.1
  | i + 1, c => logHeightLeFinrank_2 i c.unpair.2
theorem primrecGtUnpair_3 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
theorem primrecGtUnpair : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
theorem primrecInProof_2 : ∀ i, Primrec (logHeightLeFinrank_2 i)
  | 0 => primrecGtUnpair_3
  | i + 1 => (primrecInProof_2 i).comp primrecGtUnpair
theorem encodeBound_2 (n : ℕ) : ∃ B, Primrec B ∧ ∀ (σ : ℕ) (v : ℕ → ℕ), (∀ i, v i ≤ σ) → ∃ c ≤ B σ, ∀ i < n, logHeightLeFinrank_2 i c = v i := by
  induction n with
  | zero => exact ⟨_, .const 0, fun _ _ _ => ⟨0, le_rfl, fun i l => absurd l i.not_lt_zero⟩⟩
  | succ n ih =>
    obtain ⟨B, p, h⟩ := ih
    have q : Primrec fun σ => σ + B σ + 1 := Primrec.succ.comp (Primrec.nat_add.comp .id p)
    refine ⟨_, Primrec.nat_mul.comp q q, fun σ v l => ?_⟩
    obtain ⟨c, a, b⟩ := h σ (fun i => v (i + 1)) fun i => l _
    have : max (v 0) c + 1 ≤ σ + B σ + 1 := by have := l 0; omega
    refine ⟨(v 0).pair c, (Nat.pair_lt_max_add_one_sq _ _).le.trans ((sq _).trans_le (Nat.mul_le_mul this this)), ?_⟩
    rintro (_ | i) l
    · rw [logHeightLeFinrank_2, Nat.unpair_pair]
    · rw [logHeightLeFinrank_2, Nat.unpair_pair]
      exact b i (by omega)
theorem up {Γ : EncArrTopEncData} {ι κ : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, subalgebraEnd_2 (κ a)] {v : ∀ a, ι a} (h : Dt Γ v) : Dt (Γ.ixImpl κ) fun z => v z.1 :=
  h.elim fun f h => ⟨fun e => f e.unpair.1, h.1.comp primrecGtUnpair_3, fun z => (h.2 z.1).trans (congrArg (fun p : ℕ × ℕ => f p.1) (Nat.unpair_pair _ _).symm)⟩
theorem existsComputableValuationSubring (L : NatPrimrecPredNotEncData) (K : SchemeBranchSmoothCurveIntegralData) (pairUnpair : PrimrecTopCondition) (Q : (ℕ → ℕ) → (ℕ → ℂ) → ℕ → ℕ → Prop)
    (arrGt : ∀ (Γ : EncArrTopEncData) (v : Γ.α → ℕ → ℕ) k E, (∀ i, PrimrecPredEncCondition Γ (v · i)) → PrimrecPredEncCondition Γ k → PrimrecPredEncCondition Γ E → MatrixPderivGtNotAndCases Γ fun a => Q (v a) (Γ.arr a) (k a) (E a)) (co : ∀ v t, ∃ k, ∀ E, Q v t k E)
    {E : ℕ → ℕ → ℕ} (hE : Computable₂ E) (n : ℕ) : ∃ G, Computable G ∧ ∀ (σ : ℕ) (v : ℕ → ℕ), (∀ i, v i ≤ σ) → ∃ v' : ℕ → ℕ, (∀ i < n, v' i = v i) ∧ ∀ t, ∃ k ≤ G σ, Q v' t k (E (v' 0) k) := by
  obtain ⟨R, powBoundInProof_76, hR⟩ := pairIdentity_3 hE
  obtain ⟨B, pB, hB⟩ := encodeBound_2 n
  have n2Impl := fun u v a b => (K.num.1 (((top L).ixImpl fun _ => ℕ).ixImpl fun _ => ℕ) u v a b).1
  have c : PrimrecPredEncCondition (((top L).ixImpl fun _ => ℕ).ixImpl fun _ => ℕ) fun w => w.1.1.1 := up (up (K.num.2.2.2.1 (top L)))
  have m : PrimrecPredEncCondition (((top L).ixImpl fun _ => ℕ).ixImpl fun _ => ℕ) fun w => w.2 := (K.mor ((top L).ixImpl fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have p : Primrec₂ fun c m : ℕ => R m.unpair.1 ((logHeightLeFinrank_2 0 c).pair m.unpair.2) := powBoundInProof_76.comp (primrecGtUnpair_3.comp .snd) (Primrec₂.natPair.comp ((primrecInProof_2 0).comp .fst) (primrecGtUnpair.comp .snd))
  have r := n2Impl _ _ c m _ p
  have f := arrGt (((top L).ixImpl fun _ => ℕ).ixImpl fun _ => ℕ) (fun w i => logHeightLeFinrank_2 i w.1.1.1) _ _ (fun i => n2Impl _ _ c c (fun x _ => logHeightLeFinrank_2 i x) ((primrecInProof_2 i).comp .fst)) (n2Impl _ _ m m (fun x _ => x.unpair.2) (primrecGtUnpair.comp .fst))
    (n2Impl _ _ r r (fun x _ => x - 1) (Primrec.nat_sub.comp .fst (.const 1)))
  have z := (K.natInProof.1 _ _ (fun _ => True) (K.natInProof.2.1 _ _ ((K.num.1 _ _ _ r (n2Impl _ _ r r (fun _ _ => 0) (.const 0))).2.2.2 _ Primrec.eq))).1
  have g := (K.bdd ((top L).ixImpl fun _ => ℕ) (fun _ => Unit) (K.mulEqPow_2 _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (K.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z m => R m.unpair.1 ((logHeightLeFinrank_2 0 z.1.1).pair m.unpair.2) ≠ 0 ∧ Q (logHeightLeFinrank_2 · z.1.1) z.1.2 m.unpair.2 (R m.unpair.1 ((logHeightLeFinrank_2 0 z.1.1).pair m.unpair.2) - 1)) ((K.natInProof.1 _ _ _ z).2 f)
  obtain ⟨G, cG, h⟩ := pairUnpair L (fun a M => ∃ m ≤ M, R m.unpair.1 ((logHeightLeFinrank_2 0 a.1).pair m.unpair.2) ≠ 0 ∧ Q (logHeightLeFinrank_2 · a.1) a.2 m.unpair.2 (R m.unpair.1 ((logHeightLeFinrank_2 0 a.1).pair m.unpair.2) - 1)) B pB g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, by
      obtain ⟨k, q⟩ := co (logHeightLeFinrank_2 · a.1) a.2
      obtain ⟨j, w⟩ := (hR (logHeightLeFinrank_2 0 a.1) k).2
      exact ⟨_, j.pair k, le_rfl, by rw [Nat.unpair_pair]; exact ⟨w, q _⟩⟩⟩
  refine ⟨G, cG, fun σ v l => ?_⟩
  obtain ⟨x, a, b⟩ := hB σ v l
  refine ⟨(logHeightLeFinrank_2 · x), b, fun t => ?_⟩
  obtain ⟨j, l, w, q⟩ := h σ (x, t) a
  rw [(hR _ _).1 _ w] at q
  exact ⟨_, j.unpair_right_le.trans l, q⟩
abbrev I (σ s N T : ℕ) := (Fin (s + 1) × (Fin σ → Option (Fin N))) ⊕ Fin T ⊕ Fin N × Fin N
def fractionRingAlgebraMap (σ s N T : ℕ) (t : ℕ → ℂ) (i : I σ s N T) : ℂ := t (subalgebraEnd_2.cd i)
theorem aevalNeMass (K : SchemeBranchSmoothCurveIntegralData) (Γ : EncArrTopEncData) (σ s N T : Γ.α → ℕ) (hσ : PrimrecPredEncCondition Γ σ) (hN : PrimrecPredEncCondition Γ N) :
    (TotalDegreeMatrixCondition (Γ.ixImpl fun a => Fin (s a + 1)) fun z => mvPolynomialInProof_42 fun w => fractionRingAlgebraMap (σ z.1) (s z.1) (N z.1) (T z.1) (Γ.arr z.1) (.inl (z.2, w))) ∧
      (MatrixMvPolynomialCondition Γ fun a i => fractionRingAlgebraMap (σ a) (s a) (N a) (T a) (Γ.arr a) (.inr (.inl i))) ∧ MatrixMvPolynomialCondition Γ fun a u => fractionRingAlgebraMap (σ a) (s a) (N a) (T a) (Γ.arr a) (.inr (.inr u)) := by
  have l : ∀ {Δ : EncArrTopEncData} {ι : Δ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] {v : ∀ a, ι a}, Dt Δ v → ∀ (κ : Δ.α → Type) [∀ a, subalgebraEnd_2 (κ a)],
      (Dt Δ fun a => (.inl (v a) : ι a ⊕ κ a)) ∧ Dt Δ fun a => (.inr (v a) : κ a ⊕ ι a) :=
    fun h κ _ => have q := ((K.mulEqPow_2 _ _ κ 0).2.2.2.2.2.2.1 _ h).2; ⟨q.1, q.2.1⟩
  have p : ∀ {Δ : EncArrTopEncData} {ι κ : Δ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, subalgebraEnd_2 (κ a)] {v : ∀ a, ι a} {w : ∀ a, κ a}, Dt Δ w → Dt Δ v → Dt Δ fun a => (v a, w a) :=
    fun h h' => ((K.mulEqPow_2 _ _ _ 0).2.2.2.2.1 _).2 ⟨h', h⟩
  have t : ∀ (Δ : EncArrTopEncData) (ι : Δ.α → Type) [∀ a, subalgebraEnd_2 (ι a)] (v : ∀ a, ι a), Dt Δ v → matrixInProof_24 Δ fun a => Δ.arr a (subalgebraEnd_2.cd (v a)) := fun Δ ι _ v h => K.matrixGtCoeff.2.2.1 Δ (fun a => subalgebraEnd_2.cd (v a)) h
  refine ⟨((K.mNePolynomial (Γ.ixImpl fun a => Fin (s a + 1)) (fun z => Fin (N z.1)) ((K.mulEqPow_2 _ (fun _ => Unit) (fun _ => Unit) _).2.1 (up hN))).1 (fun z => σ z.1) (up hσ)).2.1 _ ?_, ?_, ?_⟩
  · have a := (K.mor (Γ.ixImpl fun a => Fin (s a + 1)) fun z => Fin (σ z.1) → Option (Fin (N z.1))).2.2.2.1
    have b := p a (up (K.mor Γ fun a => Fin (s a + 1)).2.2.2.1)
    exact (t _ _ _ (l b fun w => Fin (T w.1.1) ⊕ Fin (N w.1.1) × Fin (N w.1.1)).1 :)
  · have a := (l (K.mor Γ fun a => Fin (T a)).2.2.2.1 fun w => Fin (N w.1) × Fin (N w.1)).1
    exact (t _ _ _ (l a fun w => Fin (s w.1 + 1) × (Fin (σ w.1) → Option (Fin (N w.1)))).2 :)
  · have a := (l (K.mor Γ fun a => Fin (N a) × Fin (N a)).2.2.2.1 fun w => Fin (T w.1)).2
    exact (t _ _ _ (l a fun w => Fin (s w.1 + 1) × (Fin (σ w.1) → Option (Fin (N w.1)))).2 :)
theorem gEqInl (L : NatPrimrecPredNotEncData) (K : SchemeBranchSmoothCurveIntegralData) {σ s N T : ℕ} (G : Fin (s + 1) → MvPolynomial (Fin N) ℂ) (h : ∀ j, (G j).totalDegree ≤ σ) (y : Fin T → ℂ) (g : Fin N → Fin N → ℂ) :
    ∃ t, G = (fun j => mvPolynomialInProof_42 fun w => fractionRingAlgebraMap σ s N T t (.inl (j, w))) ∧ y = (fun i => fractionRingAlgebraMap σ s N T t (.inr (.inl i))) ∧ g = fun i j => fractionRingAlgebraMap σ s N T t (.inr (.inr (i, j))) := by
  have n : ∀ c : ℕ, PrimrecPredEncCondition (top L) fun _ => c := fun c => ⟨_, .const c, fun _ => rfl⟩
  choose c e using fun j => (((K.mNePolynomial (top L) (fun _ => Fin N) ((K.mulEqPow_2 _ (fun _ => Unit) (fun _ => Unit) _).2.1 (n N))).1 _ (n σ)).1 (0, 0) (G j)).1 (h j)
  have q : ∀ x : I σ s N T → ℂ, fractionRingAlgebraMap σ s N T (Function.extend subalgebraEnd_2.cd x 0) = x := fun x => funext fun i => subalgebraEnd_2.inj.extend_apply x 0 i
  refine ⟨Function.extend subalgebraEnd_2.cd (Sum.elim (fun p => c p.1 p.2) (Sum.elim y fun u => g u.1 u.2) : I σ s N T → ℂ) 0, ?_⟩
  rw [q]
  exact ⟨funext e, rfl, rfl⟩
end ProjectiveVarieties.E.NatIffEqNoneOrEqSomeTheory
