import Init
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

namespace MRCN.Example.Witness
abbrev Block := Fin 28

/-- Six bits per entry. The low bit selects a ray, the remaining five its rank.
Blocks 0–7 and 8–15 form opposite caps. Blocks 16–27 are the shared readers.
The search in scripts/sep_order.py need not be trusted. -/
def row : Nat → Nat
  | 0 => 231424678515584239741455945975592231123749623312448
  | 1 => 231424678472373696054635841924501151240198508253237
  | 2 => 231424676370444447902262507939694418598486746598771
  | 3 => 230682331951869034951052418272381466312761193749745
  | 4 => 149209280757360376582469129155114408488160179207279
  | 5 => 137328825664568267298062346107718322857245991181293
  | 6 => 113037203772191410897517370181932340852900292393835
  | 7 => 101159558551494983182072759227103866827097725917929
  | 8 => 89276247559455890379306593802134748167700942862941
  | 9 => 89270537958553424200020716221522782812099551598541
  | 10 => 89270540049593719687510269248178505172890495071051
  | 11 => 90012929069489346978284730441612167477436167803593
  | 12 => 183177993362810052963969797380256507102654140559943
  | 13 => 206750372340387531097854682409344622461155954954693
  | 14 => 219532713451160300066349317929098450691169932570947
  | 15 => 231410403284406303664199815046585296495488236540097
  | 16 => 153849097402337009475943317748622083619270087209409
  | 17 => 178363962504467124496950861588527985141686509801793
  | 18 => 154608805900722964013689059399584550615613571371329
  | 19 => 189481899212026877726279670898288826664688220459329
  | 20 => 143270480377035213147096431513380395051491036287553
  | 21 => 131786761811385132574158693853816634939051260301889
  | 22 => 166683637595918132835550841067822003153515301368385
  | 23 => 141971494992049333395833665887961219035370327159105
  | 24 => 178560109845114610050896907708136912068538173526337
  | 25 => 119844321709071577042579089127827219179439456031041
  | 26 => 116968060729990831161062574413955736693092133409089
  | 27 => 1951834946157525907303049663506250961565269659969
  | _ => 0

def rank (p a : Block) := (row p.val >>> (6*a.val+1)) % 32
def flag (p a : Block) := (row p.val).testBit (6*a.val)
def base (p a b : Block) := decide (rank p a < rank p b) == (flag p a == flag p b)

/-- Check separation and cyclic rotation together for a single pivot. -/
abbrev Valid (p : Block) := ∀ a b : Block, p ≠ a → p ≠ b → a ≠ b →
  rank p a ≠ rank p b ∧ base a b p = base p a b

private theorem pivot0 : Valid 0 := by decide +kernel
private theorem pivot1 : Valid 1 := by decide +kernel
private theorem pivot2 : Valid 2 := by decide +kernel
private theorem pivot3 : Valid 3 := by decide +kernel
private theorem pivot4 : Valid 4 := by decide +kernel
private theorem pivot5 : Valid 5 := by decide +kernel
private theorem pivot6 : Valid 6 := by decide +kernel
private theorem pivot7 : Valid 7 := by decide +kernel
private theorem pivot8 : Valid 8 := by decide +kernel
private theorem pivot9 : Valid 9 := by decide +kernel
private theorem pivot10 : Valid 10 := by decide +kernel
private theorem pivot11 : Valid 11 := by decide +kernel
private theorem pivot12 : Valid 12 := by decide +kernel
private theorem pivot13 : Valid 13 := by decide +kernel
private theorem pivot14 : Valid 14 := by decide +kernel
private theorem pivot15 : Valid 15 := by decide +kernel
private theorem pivot16 : Valid 16 := by decide +kernel
private theorem pivot17 : Valid 17 := by decide +kernel
private theorem pivot18 : Valid 18 := by decide +kernel
private theorem pivot19 : Valid 19 := by decide +kernel
private theorem pivot20 : Valid 20 := by decide +kernel
private theorem pivot21 : Valid 21 := by decide +kernel
private theorem pivot22 : Valid 22 := by decide +kernel
private theorem pivot23 : Valid 23 := by decide +kernel
private theorem pivot24 : Valid 24 := by decide +kernel
private theorem pivot25 : Valid 25 := by decide +kernel
private theorem pivot26 : Valid 26 := by decide +kernel
private theorem pivot27 : Valid 27 := by decide +kernel

theorem valid : ∀ p : Block, Valid p
  | ⟨0,_⟩ => pivot0
  | ⟨1,_⟩ => pivot1
  | ⟨2,_⟩ => pivot2
  | ⟨3,_⟩ => pivot3
  | ⟨4,_⟩ => pivot4
  | ⟨5,_⟩ => pivot5
  | ⟨6,_⟩ => pivot6
  | ⟨7,_⟩ => pivot7
  | ⟨8,_⟩ => pivot8
  | ⟨9,_⟩ => pivot9
  | ⟨10,_⟩ => pivot10
  | ⟨11,_⟩ => pivot11
  | ⟨12,_⟩ => pivot12
  | ⟨13,_⟩ => pivot13
  | ⟨14,_⟩ => pivot14
  | ⟨15,_⟩ => pivot15
  | ⟨16,_⟩ => pivot16
  | ⟨17,_⟩ => pivot17
  | ⟨18,_⟩ => pivot18
  | ⟨19,_⟩ => pivot19
  | ⟨20,_⟩ => pivot20
  | ⟨21,_⟩ => pivot21
  | ⟨22,_⟩ => pivot22
  | ⟨23,_⟩ => pivot23
  | ⟨24,_⟩ => pivot24
  | ⟨25,_⟩ => pivot25
  | ⟨26,_⟩ => pivot26
  | ⟨27,_⟩ => pivot27
  | ⟨n+28,h⟩ => by omega

end MRCN.Example.Witness
