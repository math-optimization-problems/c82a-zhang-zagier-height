module

public import ZhangZagierLB.FixedPoint

@[expose] public section

namespace ZhangZagierC82a


@[inline] def bNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem bNat_eq {α : Type} (x : Nat) (k : Nat → α) : bNat x k = k x := by
  cases x <;> rfl

@[inline] def flStep (x r pw k : Nat) (cont : Nat → Nat → Nat) : Nat :=
  bNat x fun x => bNat r fun r =>
  if x ≥ pw then cont (x / pw) (r + k) else cont x r

def fastLog2N (x : Nat) : Nat :=
  flStep x 0 18446744073709551616 64 fun x r =>
  flStep x r 4294967296 32 fun x r =>
  flStep x r 65536 16 fun x r =>
  flStep x r 256 8 fun x r =>
  flStep x r 16 4 fun x r =>
  flStep x r 4 2 fun x r =>
  if x ≥ 2 then r + 1 else r

def pow2Fast (k : Nat) : Nat :=
  if k == 0 then 1
  else if k < 32 then
    if k < 16 then
      if k < 8 then
        if k < 4 then (if k < 2 then 2 else if k == 2 then 4 else 8)
        else (if k < 6 then (if k == 4 then 16 else 32) else (if k == 6 then 64 else 128))
      else 256 * (1 <<< (k - 8))
    else 65536 * (1 <<< (k - 16))
  else 4294967296 * (1 <<< (k - 32))

def logLutLoFn (idx : Nat) : Nat :=
  (if idx < 32 then (if idx < 16 then (if idx < 8 then (if idx < 4 then (if idx < 2 then (if idx < 1 then 35047644794978 else 104335159547582) else (if idx < 3 then 172572822992357 else 239791975746439)) else (if idx < 6 then (if idx < 5 then 306022575650728 else 371293277938044) else (if idx < 7 then 435631509674409 else 499063538957421))) else (if idx < 12 then (if idx < 10 then (if idx < 9 then 561614539308707 else 623308649655531) else (if idx < 11 then 684169030259174 else 744217914914430)) else (if idx < 14 then (if idx < 13 then 803476659714619 else 861965788649752) else (if idx < 15 then 919705036281506 else 976713387717008)))) else (if idx < 24 then (if idx < 20 then (if idx < 18 then (if idx < 17 then 1033009116084073 else 1088609817692957) else (if idx < 19 then 1143532445053959 else 1197793337905836)) else (if idx < 22 then (if idx < 21 then 1251408252397173 else 1304392388551071) else (if idx < 23 then 1356760416132940 else 1408526499031535))) else (if idx < 28 then (if idx < 26 then (if idx < 25 then 1459704318254621 else 1510307093632657) else (if idx < 27 then 1560347604316634 else 1609838208149613)) else (if idx < 30 then (if idx < 29 then 1658790859985375 else 1707217129022138) else (if idx < 31 then 1755128215214248 else 1802534964819991))))) else (if idx < 48 then (if idx < 40 then (if idx < 36 then (if idx < 34 then (if idx < 33 then 1849447885139637 else 1895877158493710) else (if idx < 35 then 1941832655488048 else 1987323947608901)) else (if idx < 38 then (if idx < 37 then 2032360319188206 else 2076950778776514) else (if idx < 39 then 2121104069958397 else 2164828681642787))) else (if idx < 44 then (if idx < 42 then (if idx < 41 then 2208132857858589 else 2251024607083801) else (if idx < 43 then 2293511711134553 else 2335601733638786)) else (if idx < 46 then (if idx < 45 then 2377302028117561 else 2418619745695695) else (if idx < 47 then 2459561842461891 else 2500135086497284)))) else (if idx < 56 then (if idx < 52 then (if idx < 50 then (if idx < 49 then 2540346064590249 else 2580201188654040) else (if idx < 51 then 2619706701862968 else 2658868684521766)) else (if idx < 54 then (if idx < 53 then 2697693059681963 else 2736185598518221) else (if idx < 55 then 2774351925476866 else 2812197523208082))) else (if idx < 60 then (if idx < 58 then (if idx < 57 then 2849727737292582 else 2886947780772961) else (if idx < 59 then 2923862738499340 else 2960477571298343)) else (if idx < 62 then (if idx < 61 then 2996797119973950 else 3032826109148342) else (if idx < 63 then 3068569150950307 else 3104030748558428))))))

def logLutHiFn (idx : Nat) : Nat :=
  (if idx < 32 then (if idx < 16 then (if idx < 8 then (if idx < 4 then (if idx < 2 then (if idx < 1 then 35047644794999 else 104335159547604) else (if idx < 3 then 172572822992378 else 239791975746460)) else (if idx < 6 then (if idx < 5 then 306022575650749 else 371293277938065) else (if idx < 7 then 435631509674431 else 499063538957442))) else (if idx < 12 then (if idx < 10 then (if idx < 9 then 561614539308728 else 623308649655553) else (if idx < 11 then 684169030259196 else 744217914914451)) else (if idx < 14 then (if idx < 13 then 803476659714640 else 861965788649773) else (if idx < 15 then 919705036281529 else 976713387717031)))) else (if idx < 24 then (if idx < 20 then (if idx < 18 then (if idx < 17 then 1033009116084097 else 1088609817692980) else (if idx < 19 then 1143532445053981 else 1197793337905858)) else (if idx < 22 then (if idx < 21 then 1251408252397195 else 1304392388551092) else (if idx < 23 then 1356760416132963 else 1408526499031556))) else (if idx < 28 then (if idx < 26 then (if idx < 25 then 1459704318254643 else 1510307093632679) else (if idx < 27 then 1560347604316658 else 1609838208149637)) else (if idx < 30 then (if idx < 29 then 1658790859985398 else 1707217129022160) else (if idx < 31 then 1755128215214269 else 1802534964820014))))) else (if idx < 48 then (if idx < 40 then (if idx < 36 then (if idx < 34 then (if idx < 33 then 1849447885139660 else 1895877158493732) else (if idx < 35 then 1941832655488071 else 1987323947608925)) else (if idx < 38 then (if idx < 37 then 2032360319188228 else 2076950778776536) else (if idx < 39 then 2121104069958421 else 2164828681642810))) else (if idx < 44 then (if idx < 42 then (if idx < 41 then 2208132857858612 else 2251024607083824) else (if idx < 43 then 2293511711134577 else 2335601733638808)) else (if idx < 46 then (if idx < 45 then 2377302028117583 else 2418619745695718) else (if idx < 47 then 2459561842461913 else 2500135086497307)))) else (if idx < 56 then (if idx < 52 then (if idx < 50 then (if idx < 49 then 2540346064590272 else 2580201188654063) else (if idx < 51 then 2619706701862991 else 2658868684521790)) else (if idx < 54 then (if idx < 53 then 2697693059681985 else 2736185598518243) else (if idx < 55 then 2774351925476889 else 2812197523208104))) else (if idx < 60 then (if idx < 58 then (if idx < 57 then 2849727737292604 else 2886947780772983) else (if idx < 59 then 2923862738499365 else 2960477571298365)) else (if idx < 62 then (if idx < 61 then 2996797119973972 else 3032826109148365) else (if idx < 63 then 3068569150950329 else 3104030748558451))))))

def fastLogNat52 (x : Nat) : FpInterval :=
  if x == 0 then ⟨-100 * SCALE_INT, -100 * SCALE_INT⟩
  else
    bNat (fastLog2N x) fun b =>
    bNat (if b ≥ 52 then pow2Fast (b - 52) else 1) fun qDen =>
    bNat (if b ≥ 52 then 1 else pow2Fast (52 - b)) fun qMul =>
    bNat (if b ≥ 52 then x / qDen else x * qMul) fun m =>
    bNat ((m - SCALE_NAT) / 70368744177664) fun idx =>
    bNat (SCALE_NAT + idx * 70368744177664 + 35184372088832) fun c =>
    bNat (x * qMul) fun xs =>
    bNat (c * qDen) fun cs =>
    let pos := xs ≥ cs
    bNat (if pos then xs - cs else cs - xs) fun diff =>
    bNat (xs + cs) fun sum =>
    bNat ((diff * SCALE_NAT) / sum) fun yLo =>
    bNat (yLo + 1) fun yHi =>
    bNat ((yLo * yLo) / SCALE_NAT) fun y2Lo =>
    bNat ((yHi * yHi + SCALE_NAT - 1) / SCALE_NAT) fun y2Hi =>
    bNat ((y2Lo * yLo) / (3 * SCALE_NAT)) fun t3Lo =>
    bNat ((y2Hi * yHi + 3 * SCALE_NAT - 1) / (3 * SCALE_NAT)) fun t3Hi =>
    bNat ((y2Lo * y2Lo * yLo) / (5 * SCALE_NAT * SCALE_NAT)) fun t5Lo =>
    bNat ((y2Hi * y2Hi * yHi) / (5 * SCALE_NAT * SCALE_NAT) + 2) fun t5Hi =>
    bNat (2 * (yLo + t3Lo + t5Lo)) fun serLo =>
    bNat (2 * (yHi + t3Hi + t5Hi)) fun serHi =>
    let e : Int := Int.ofNat b - 52
    let bLo := Int.ofNat (logLutLoFn idx) + (if e ≥ 0 then e * ln2Lo52 else e * ln2Hi52)
    let bHi := Int.ofNat (logLutHiFn idx) + (if e ≥ 0 then e * ln2Hi52 else e * ln2Lo52)
    if pos then ⟨bLo + Int.ofNat serLo - 2, bHi + Int.ofNat serHi + 2⟩
    else ⟨bLo - Int.ofNat serHi - 2, bHi - Int.ofNat serLo + 2⟩

theorem pow2Fast_ok :
    (List.range 64).all (fun k => pow2Fast k == 2 ^ k) = true := by
  decide +kernel

theorem logLut_ok :
    (List.range 64).all (fun idx =>
      let c := SCALE_NAT + idx * 70368744177664 + 35184372088832
      let l := logNat52 c
      Int.ofNat (logLutLoFn idx) == l.lo &&
      Int.ofNat (logLutHiFn idx) == l.hi &&
      logLutHiFn idx ≤ logLutLoFn idx + 160) = true := by
  decide +kernel

end ZhangZagierC82a
