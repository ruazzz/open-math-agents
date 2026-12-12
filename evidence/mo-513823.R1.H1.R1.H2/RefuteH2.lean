import OMAReductions.R_mo_513823_R1_H1_R1
import Original

/- Refutation of the nonassociative small-image step of #168503.
   Original is proofs/mo-513823.lean from #151875, unchanged. -/

open Finset MO513823.Counter

namespace MO513823.Counter

lemma idem_join (p : ℕ) [Fact (Nat.Prime p)] (hp : (2 : F p) ≠ 0) (x : S p) :
    joinOp p x x = x := by
  apply ext_values
  · simp
  intro h hh
  have hx : tag p x ⊆ window h := (Finset.union_subset_iff.mp hh).1
  rw [rd_join p x x h hx hx]
  have avg (a : F p) : (a + a) / 2 = a := by
    rw [div_eq_iff hp]; ring
  simp [half, avg]

/-- At label zero take the zero polynomial and T. On window 20
    the linear coefficients of (x*x)*y and x*(x*y) are 1/2 and 1/4. -/
lemma not_assoc_join [Fact (Nat.Prime 8191)] (h2 : (2 : F 8191) ≠ 0) :
    ¬ ∀ x y z : S 8191, joinOp 8191 (joinOp 8191 x y) z =
      joinOp 8191 x (joinOp 8191 y z) := by
  let point (t : F 8191) : S 8191 :=
    ⟨oneTag 0, fun _ => ⟨(0,t,0), by
      intro j hj
      have hj' : (0 : K) = j := Finset.singleton_inj.mp hj
      subst j
      simp [MO513823.Hyperplane.ev, label]⟩⟩
  intro ha
  have he := congrArg (fun w => (rd 8191 w 20).2.1) (ha (point 0) (point 0) (point 1))
  have hw (t : F 8191) : tag 8191 (point t) ⊆ window 20 := by
    change ({0} : Finset K) ⊆ window 20
    decide
  have hv (t : F 8191) : rd 8191 (point t) 20 = (0,t,0) := by
    rw [rd, dif_pos (hw t)]
  rw [rd_join 8191 (joinOp 8191 (point 0) (point 0)) (point 1) 20 (Finset.union_subset (hw 0) (hw 0)) (hw 1),
      rd_join 8191 (point 0) (joinOp 8191 (point 0) (point 1)) 20 (hw 0) (Finset.union_subset (hw 0) (hw 1)),
      rd_join _ _ _ _ (hw 0) (hw 0), rd_join _ _ _ _ (hw 0) (hw 1), hv, hv] at he
  simp only [half, add_zero, zero_add, zero_div] at he
  have h1 : (1 : F 8191) = 1 / 2 := (div_left_inj' h2).mp he
  have h12 : (1 : F 8191) * 2 = 1 := (eq_div_iff h2).mp h1
  exact one_ne_zero (α := F 8191) (by linear_combination h12)

end MO513823.Counter

theorem OMA.refuteH2 : ¬ OMA.R_mo_513823_R1_H1_R1.H2 := by
  classical
  let : Fact (Nat.Prime 8191) := ⟨by norm_num⟩
  have h2 : (2 : F 8191) ≠ 0 := by decide
  let n := Fintype.card (S 8191)
  have hn : n = 21*8191^26 + (rest 8191).card := card_total 8191
  have hr := card_rest 8191
  have hnpos : 3 ≤ n := by omega
  let e : Fin n ≃ S 8191 := (Fintype.equivFin (S 8191)).symm
  let op (a b : Fin n) := e.symm (joinOp 8191 (e a) (e b))
  have comm (a b : Fin n) : op a b = op b a :=
    congrArg e.symm (comm_join 8191 _ _)
  have dist (a b c : Fin n) : op (op a b) c = op (op a c) (op b c) := by
    simp only [op, Equiv.apply_symm_apply]
    exact congrArg e.symm (dist_join 8191 h2 _ _ _)
  have idem (a : Fin n) : op a a = a := by simp only [op, idem_join 8191 h2, Equiv.symm_apply_apply]
  have na : ¬ ∀ a b c, op (op a b) c = op a (op b c) := by
    intro h
    apply not_assoc_join h2
    intro x y z
    simpa only [op, Equiv.apply_symm_apply] using
      congrArg e (h (e.symm x) (e.symm y) (e.symm z))
  intro hall
  have overlap : ∃ a b : Fin n, a ≠ b ∧ (n - 1) / 2 ≤ ∑ z : Fin n, min
      (univ.filter (fun x => x ≠ b ∧ op a x = z)).card
      (univ.filter (fun y => y ≠ a ∧ op b y = z)).card := by
    by_cases himages : ∃ a b : Fin n, a ≠ b ∧ (n - 1) / 2 + 1 ≤
        ((univ.image (op a)) ∩ (univ.image (op b))).card
    case neg => exact hall n hnpos op comm dist idem na himages
    -- Large common images already suffice, as in #168503.
    obtain ⟨a, b, hab, hcard⟩ := himages
    refine ⟨a, b, hab, (Nat.le_sub_one_of_lt hcard).trans ?_⟩
    let kept := ((univ.image (op a)) ∩ (univ.image (op b))).erase (op a b)
    refine (show _ ≤ kept.card from pred_card_le_card_erase).trans ?_
    rw [card_eq_sum_ones kept]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (subset_univ kept))
    intro z hz
    obtain ⟨hne, hcommon⟩ := mem_erase.mp hz
    obtain ⟨ha, hb⟩ := mem_inter.mp hcommon
    have one_le_fiber (f : Fin n → Fin n) (t : Fin n) (hz : z ∈ univ.image f) (ht : z ≠ f t) :
        1 ≤ (univ.filter (fun x => x ≠ t ∧ f x = z)).card := by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hz
      have hxt : x ≠ t := mt (congrArg f) ht
      exact one_le_card.mpr ⟨x, by simp [hxt]⟩
    exact le_min (one_le_fiber _ _ ha hne) (one_le_fiber _ _ hb ((comm a b) ▸ hne))
  obtain ⟨a,b,hab,h⟩ := overlap
  obtain ⟨x,y,hx,hy,hm⟩ := OMA.R_mo_513823_R1.row_match op a b h
  let X := e ∘ x
  let Y := e ∘ y
  have hX : Function.Injective X := e.injective.comp hx
  have hY : Function.Injective Y := e.injective.comp hy
  have hM (l) : joinOp 8191 (e a) (X l) = joinOp 8191 (e b) (Y l) :=
    e.symm.injective (hm l).2.2
  by_cases ht : tag 8191 (e a) = tag 8191 (e b)
  · obtain ⟨G,hg,avoid⟩ := same_rows 8191 (by decide) h2 (e a) (e b) ht (e.injective.ne hab)
    exact budget_same hn hr rfl hg (Finset.card_le_univ G)
      (sparse_match_bound _ _ _ G avoid X Y hX hY hM)
  · exact budget_single hn hr rfl (distinct_tags_bound _ _ _ ht X Y hX hY hM)
