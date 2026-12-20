module

public import ConstantWeight.Reduction

/-! # Support prefixes, part 1 -/

@[expose] public section
set_option Elab.async false

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n00011 : Solved ⟨11,0x21181412110c0a09060503,1,0x1000101160001011400000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00012 : Solved ⟨11,0x22181412110c0a09060503,1,0x1000101160001011000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00013 : Solved ⟨11,0x24181412110c0a09060503,1,0x1000101160001010000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00014 : Solved ⟨11,0x28181412110c0a09060503,1,0x1000101160001000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n00015 : Solved ⟨11,0x30181412110c0a09060503,1,0x1000101160000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n00016 : Solved ⟨11,0x41181412110c0a09060503,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00017 : Solved ⟨11,0x42181412110c0a09060503,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00018 : Solved ⟨11,0x44181412110c0a09060503,1,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00019 : Solved ⟨11,0x48181412110c0a09060503,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n00020 : Solved ⟨11,0x50181412110c0a09060503,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n00021 : Solved ⟨11,0x60181412110c0a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x60181412110c0a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00010 : Solved ⟨10,0x181412110c0a09060503,2,0x1000101160001011600000000⟩ :=
  fork (s:=⟨10,0x181412110c0a09060503,2,0x1000101160001011600000000⟩) (includeChild 33 n00011 (includeChild 34 n00012 (includeChild 36 n00013 (includeChild 40 n00014 (includeChild 48 n00015 (includeChild 65 n00016 (includeChild 66 n00017 (includeChild 68 n00018 (includeChild 72 n00019 (includeChild 80 n00020 (includeChild 96 n00021 (noneLeft _)))))))))))) (by decide +kernel)
theorem n00022 : Solved ⟨10,0x211412110c0a09060503,2,0x1000101160001011400000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00023 : Solved ⟨10,0x221412110c0a09060503,2,0x1000101160001011000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00024 : Solved ⟨10,0x241412110c0a09060503,2,0x1000101160001010000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00027 : Solved ⟨12,0x4130281412110c0a09060503,0,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00028 : Solved ⟨12,0x4230281412110c0a09060503,0,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00029 : Solved ⟨12,0x4430281412110c0a09060503,0,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00030 : Solved ⟨12,0x4830281412110c0a09060503,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n00031 : Solved ⟨12,0x5030281412110c0a09060503,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n00032 : Solved ⟨12,0x6030281412110c0a09060503,0,0x0⟩ :=
  identify 945 0xfedcb9a215804736 0x6521034 (by decide +kernel)
theorem n00026 : Solved ⟨11,0x30281412110c0a09060503,1,0x1000101160000000000000000⟩ :=
  fork (s:=⟨11,0x30281412110c0a09060503,1,0x1000101160000000000000000⟩) (includeChild 65 n00027 (includeChild 66 n00028 (includeChild 68 n00029 (includeChild 72 n00030 (includeChild 80 n00031 (includeChild 96 n00032 (noneLeft _))))))) (by decide +kernel)
theorem n00033 : Solved ⟨11,0x41281412110c0a09060503,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00034 : Solved ⟨11,0x42281412110c0a09060503,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00035 : Solved ⟨11,0x44281412110c0a09060503,1,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00036 : Solved ⟨11,0x48281412110c0a09060503,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n00038 : Solved ⟨12,0x6050281412110c0a09060503,0,0x0⟩ :=
  identify 947 0xfedcba9215804736 0x6521034 (by decide +kernel)
theorem n00037 : Solved ⟨11,0x50281412110c0a09060503,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨11,0x50281412110c0a09060503,1,0x1000000000000000000000000⟩) (includeChild 96 n00038 (noneLeft _)) (by decide +kernel)
theorem n00039 : Solved ⟨11,0x60281412110c0a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x60281412110c0a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00025 : Solved ⟨10,0x281412110c0a09060503,2,0x1000101160001000000000000⟩ :=
  fork (s:=⟨10,0x281412110c0a09060503,2,0x1000101160001000000000000⟩) (includeChild 48 n00026 (includeChild 65 n00033 (includeChild 66 n00034 (includeChild 68 n00035 (includeChild 72 n00036 (includeChild 80 n00037 (includeChild 96 n00039 (noneLeft _)))))))) (by decide +kernel)
theorem n00040 : Solved ⟨10,0x301412110c0a09060503,2,0x1000101160000000000000000⟩ :=
  smaller 0x9543876210 0x6534210 9 (by decide +kernel)
theorem n00041 : Solved ⟨10,0x411412110c0a09060503,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00042 : Solved ⟨10,0x421412110c0a09060503,2,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00043 : Solved ⟨10,0x441412110c0a09060503,2,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00044 : Solved ⟨10,0x481412110c0a09060503,2,0x1000100000000000000000000⟩ :=
  smaller 0x9876543210 0x5643210 9 (by decide +kernel)
theorem n00045 : Solved ⟨10,0x501412110c0a09060503,2,0x1000000000000000000000000⟩ :=
  smaller 0x9876543210 0x5643210 9 (by decide +kernel)
theorem n00046 : Solved ⟨10,0x601412110c0a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x601412110c0a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00009 : Solved ⟨9,0x1412110c0a09060503,3,0x1000101160001011601000000⟩ :=
  fork (s:=⟨9,0x1412110c0a09060503,3,0x1000101160001011601000000⟩) (includeChild 24 n00010 (includeChild 33 n00022 (includeChild 34 n00023 (includeChild 36 n00024 (includeChild 40 n00025 (includeChild 48 n00040 (includeChild 65 n00041 (includeChild 66 n00042 (includeChild 68 n00043 (includeChild 72 n00044 (includeChild 80 n00045 (includeChild 96 n00046 (noneLeft _))))))))))))) (by decide +kernel)
theorem n00047 : Solved ⟨9,0x1812110c0a09060503,3,0x1000101160001011600000000⟩ :=
  smaller 0x876521430 0x6542310 8 (by decide +kernel)
theorem n00048 : Solved ⟨9,0x2112110c0a09060503,3,0x1000101160001011400000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00049 : Solved ⟨9,0x2212110c0a09060503,3,0x1000101160001011000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00053 : Solved ⟨12,0x4130282412110c0a09060503,0,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00054 : Solved ⟨12,0x4230282412110c0a09060503,0,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00055 : Solved ⟨12,0x4430282412110c0a09060503,0,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00056 : Solved ⟨12,0x4830282412110c0a09060503,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n00057 : Solved ⟨12,0x5030282412110c0a09060503,0,0x1000000000000000000000000⟩ :=
  identify 9 0xfedcb89a02471365 0x6510234 (by decide +kernel)
theorem n00058 : Solved ⟨12,0x6030282412110c0a09060503,0,0x0⟩ :=
  smaller 0xba7698042315 0x6451032 11 (by decide +kernel)
theorem n00052 : Solved ⟨11,0x30282412110c0a09060503,1,0x1000101160000000000000000⟩ :=
  fork (s:=⟨11,0x30282412110c0a09060503,1,0x1000101160000000000000000⟩) (includeChild 65 n00053 (includeChild 66 n00054 (includeChild 68 n00055 (includeChild 72 n00056 (includeChild 80 n00057 (includeChild 96 n00058 (noneLeft _))))))) (by decide +kernel)
theorem n00059 : Solved ⟨11,0x41282412110c0a09060503,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00060 : Solved ⟨11,0x42282412110c0a09060503,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00061 : Solved ⟨11,0x44282412110c0a09060503,1,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00062 : Solved ⟨11,0x48282412110c0a09060503,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n00064 : Solved ⟨12,0x6050282412110c0a09060503,0,0x0⟩ :=
  identify 968 0xfecdab7698543210 0x6453210 (by decide +kernel)
theorem n00063 : Solved ⟨11,0x50282412110c0a09060503,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨11,0x50282412110c0a09060503,1,0x1000000000000000000000000⟩) (includeChild 96 n00064 (noneLeft _)) (by decide +kernel)
theorem n00065 : Solved ⟨11,0x60282412110c0a09060503,1,0x0⟩ :=
  smaller 0xa7698042315 0x6451032 10 (by decide +kernel)
theorem n00051 : Solved ⟨10,0x282412110c0a09060503,2,0x1000101160001000000000000⟩ :=
  fork (s:=⟨10,0x282412110c0a09060503,2,0x1000101160001000000000000⟩) (includeChild 48 n00052 (includeChild 65 n00059 (includeChild 66 n00060 (includeChild 68 n00061 (includeChild 72 n00062 (includeChild 80 n00063 (includeChild 96 n00065 (noneLeft _)))))))) (by decide +kernel)
theorem n00067 : Solved ⟨11,0x41302412110c0a09060503,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00068 : Solved ⟨11,0x42302412110c0a09060503,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00069 : Solved ⟨11,0x44302412110c0a09060503,1,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00071 : Solved ⟨12,0x5048302412110c0a09060503,0,0x1000000000000000000000000⟩ :=
  identify 48 0xfedcab8902471365 0x6510234 (by decide +kernel)
theorem n00072 : Solved ⟨12,0x6048302412110c0a09060503,0,0x0⟩ :=
  identify 861 0xfecdba9768215043 0x6452103 (by decide +kernel)
theorem n00070 : Solved ⟨11,0x48302412110c0a09060503,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨11,0x48302412110c0a09060503,1,0x1000100000000000000000000⟩) (includeChild 80 n00071 (includeChild 96 n00072 (noneLeft _))) (by decide +kernel)
theorem n00074 : Solved ⟨12,0x6050302412110c0a09060503,0,0x0⟩ :=
  identify 859 0xfecdba4358902716 0x6351024 (by decide +kernel)
theorem n00073 : Solved ⟨11,0x50302412110c0a09060503,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨11,0x50302412110c0a09060503,1,0x1000000000000000000000000⟩) (includeChild 96 n00074 (noneLeft _)) (by decide +kernel)
theorem n00075 : Solved ⟨11,0x60302412110c0a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x60302412110c0a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00066 : Solved ⟨10,0x302412110c0a09060503,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨10,0x302412110c0a09060503,2,0x1000101160000000000000000⟩) (includeChild 65 n00067 (includeChild 66 n00068 (includeChild 68 n00069 (includeChild 72 n00070 (includeChild 80 n00073 (includeChild 96 n00075 (noneLeft _))))))) (by decide +kernel)
theorem n00076 : Solved ⟨10,0x412412110c0a09060503,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00077 : Solved ⟨10,0x422412110c0a09060503,2,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00078 : Solved ⟨10,0x442412110c0a09060503,2,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00080 : Solved ⟨11,0x50482412110c0a09060503,1,0x1000000000000000000000000⟩ :=
  smaller 0x8a976521430 0x5642310 9 (by decide +kernel)
theorem n00081 : Solved ⟨11,0x60482412110c0a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x60482412110c0a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00079 : Solved ⟨10,0x482412110c0a09060503,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x482412110c0a09060503,2,0x1000100000000000000000000⟩) (includeChild 80 n00080 (includeChild 96 n00081 (noneLeft _))) (by decide +kernel)
theorem n00083 : Solved ⟨11,0x60502412110c0a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x60502412110c0a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00082 : Solved ⟨10,0x502412110c0a09060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x502412110c0a09060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00083 (noneLeft _)) (by decide +kernel)
theorem n00084 : Solved ⟨10,0x602412110c0a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x602412110c0a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00050 : Solved ⟨9,0x2412110c0a09060503,3,0x1000101160001010000000000⟩ :=
  fork (s:=⟨9,0x2412110c0a09060503,3,0x1000101160001010000000000⟩) (includeChild 40 n00051 (includeChild 48 n00066 (includeChild 65 n00076 (includeChild 66 n00077 (includeChild 68 n00078 (includeChild 72 n00079 (includeChild 80 n00082 (includeChild 96 n00084 (noneLeft _))))))))) (by decide +kernel)
theorem n00085 : Solved ⟨9,0x2812110c0a09060503,3,0x1000101160001000000000000⟩ :=
  smaller 0x876521430 0x6542310 8 (by decide +kernel)
theorem n00087 : Solved ⟨10,0x413012110c0a09060503,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00088 : Solved ⟨10,0x423012110c0a09060503,2,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00089 : Solved ⟨10,0x443012110c0a09060503,2,0x1000101000000000000000000⟩ :=
  smaller 0x8976543210 0x5643210 8 (by decide +kernel)
theorem n00090 : Solved ⟨10,0x483012110c0a09060503,2,0x1000100000000000000000000⟩ :=
  smaller 0x8976543210 0x5643210 8 (by decide +kernel)
theorem n00092 : Solved ⟨11,0x60503012110c0a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x60503012110c0a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00091 : Solved ⟨10,0x503012110c0a09060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x503012110c0a09060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00092 (noneLeft _)) (by decide +kernel)
theorem n00093 : Solved ⟨10,0x603012110c0a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x603012110c0a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00086 : Solved ⟨9,0x3012110c0a09060503,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x3012110c0a09060503,3,0x1000101160000000000000000⟩) (includeChild 65 n00087 (includeChild 66 n00088 (includeChild 68 n00089 (includeChild 72 n00090 (includeChild 80 n00091 (includeChild 96 n00093 (noneLeft _))))))) (by decide +kernel)
theorem n00094 : Solved ⟨9,0x4112110c0a09060503,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00095 : Solved ⟨9,0x4212110c0a09060503,3,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00096 : Solved ⟨9,0x4412110c0a09060503,3,0x1000101000000000000000000⟩ :=
  smaller 0x876543210 0x5643210 8 (by decide +kernel)
theorem n00097 : Solved ⟨9,0x4812110c0a09060503,3,0x1000100000000000000000000⟩ :=
  smaller 0x876543210 0x5643210 8 (by decide +kernel)
theorem n00098 : Solved ⟨9,0x5012110c0a09060503,3,0x1000000000000000000000000⟩ :=
  smaller 0x876543210 0x5643210 8 (by decide +kernel)
theorem n00099 : Solved ⟨9,0x6012110c0a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x6012110c0a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00008 : Solved ⟨8,0x12110c0a09060503,4,0x1000101160001011601100000⟩ :=
  fork (s:=⟨8,0x12110c0a09060503,4,0x1000101160001011601100000⟩) (includeChild 20 n00009 (includeChild 24 n00047 (includeChild 33 n00048 (includeChild 34 n00049 (includeChild 36 n00050 (includeChild 40 n00085 (includeChild 48 n00086 (includeChild 65 n00094 (includeChild 66 n00095 (includeChild 68 n00096 (includeChild 72 n00097 (includeChild 80 n00098 (includeChild 96 n00099 (noneLeft _)))))))))))))) (by decide +kernel)
theorem n00100 : Solved ⟨8,0x14110c0a09060503,4,0x1000101160001011601000000⟩ :=
  smaller 0x76453201 0x6543120 7 (by decide +kernel)
theorem n00101 : Solved ⟨8,0x18110c0a09060503,4,0x1000101160001011600000000⟩ :=
  smaller 0x76521430 0x6542310 7 (by decide +kernel)
theorem n00102 : Solved ⟨8,0x21110c0a09060503,4,0x1000101160001011400000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00104 : Solved ⟨9,0x2422110c0a09060503,3,0x1000101160001010000000000⟩ :=
  smaller 0x687534120 0x6453201 7 (by decide +kernel)
theorem n00105 : Solved ⟨9,0x2822110c0a09060503,3,0x1000101160001000000000000⟩ :=
  smaller 0x876521430 0x6542310 8 (by decide +kernel)
theorem n00107 : Solved ⟨10,0x413022110c0a09060503,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00108 : Solved ⟨10,0x423022110c0a09060503,2,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00110 : Solved ⟨11,0x48443022110c0a09060503,1,0x1000100000000000000000000⟩ :=
  smaller 0x87a96453201 0x5643120 8 (by decide +kernel)
theorem n00112 : Solved ⟨12,0x6050443022110c0a09060503,0,0x0⟩ :=
  identify 299 0xcdef5438a6b79210 0x3456210 (by decide +kernel)
theorem n00111 : Solved ⟨11,0x50443022110c0a09060503,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨11,0x50443022110c0a09060503,1,0x1000000000000000000000000⟩) (includeChild 96 n00112 (noneLeft _)) (by decide +kernel)
theorem n00113 : Solved ⟨11,0x60443022110c0a09060503,1,0x0⟩ :=
  smaller 0xa9867534120 0x6453201 10 (by decide +kernel)
theorem n00109 : Solved ⟨10,0x443022110c0a09060503,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x443022110c0a09060503,2,0x1000101000000000000000000⟩) (includeChild 72 n00110 (includeChild 80 n00111 (includeChild 96 n00113 (noneLeft _)))) (by decide +kernel)
theorem n00114 : Solved ⟨10,0x483022110c0a09060503,2,0x1000100000000000000000000⟩ :=
  smaller 0x9876521430 0x6542310 9 (by decide +kernel)
theorem n00116 : Solved ⟨11,0x60503022110c0a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x60503022110c0a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00115 : Solved ⟨10,0x503022110c0a09060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x503022110c0a09060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00116 (noneLeft _)) (by decide +kernel)
theorem n00117 : Solved ⟨10,0x603022110c0a09060503,2,0x0⟩ :=
  smaller 0x9867534120 0x6453201 9 (by decide +kernel)
theorem n00106 : Solved ⟨9,0x3022110c0a09060503,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x3022110c0a09060503,3,0x1000101160000000000000000⟩) (includeChild 65 n00107 (includeChild 66 n00108 (includeChild 68 n00109 (includeChild 72 n00114 (includeChild 80 n00115 (includeChild 96 n00117 (noneLeft _))))))) (by decide +kernel)
theorem n00118 : Solved ⟨9,0x4122110c0a09060503,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00119 : Solved ⟨9,0x4222110c0a09060503,3,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00121 : Solved ⟨10,0x484422110c0a09060503,2,0x1000100000000000000000000⟩ :=
  smaller 0x7986453201 0x5643120 8 (by decide +kernel)
theorem n00122 : Solved ⟨10,0x504422110c0a09060503,2,0x1000000000000000000000000⟩ :=
  smaller 0x7986453201 0x5643120 8 (by decide +kernel)
theorem n00123 : Solved ⟨10,0x604422110c0a09060503,2,0x0⟩ :=
  smaller 0x9867534120 0x6453201 9 (by decide +kernel)
theorem n00120 : Solved ⟨9,0x4422110c0a09060503,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4422110c0a09060503,3,0x1000101000000000000000000⟩) (includeChild 72 n00121 (includeChild 80 n00122 (includeChild 96 n00123 (noneLeft _)))) (by decide +kernel)
theorem n00124 : Solved ⟨9,0x4822110c0a09060503,3,0x1000100000000000000000000⟩ :=
  smaller 0x876521430 0x6542310 8 (by decide +kernel)
theorem n00126 : Solved ⟨10,0x605022110c0a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x605022110c0a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00125 : Solved ⟨9,0x5022110c0a09060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5022110c0a09060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00126 (noneLeft _)) (by decide +kernel)
theorem n00127 : Solved ⟨9,0x6022110c0a09060503,3,0x0⟩ :=
  smaller 0x867534120 0x6453201 8 (by decide +kernel)
theorem n00103 : Solved ⟨8,0x22110c0a09060503,4,0x1000101160001011000000000⟩ :=
  fork (s:=⟨8,0x22110c0a09060503,4,0x1000101160001011000000000⟩) (includeChild 36 n00104 (includeChild 40 n00105 (includeChild 48 n00106 (includeChild 65 n00118 (includeChild 66 n00119 (includeChild 68 n00120 (includeChild 72 n00124 (includeChild 80 n00125 (includeChild 96 n00127 (noneLeft _)))))))))) (by decide +kernel)
theorem n00128 : Solved ⟨8,0x24110c0a09060503,4,0x1000101160001010000000000⟩ :=
  smaller 0x76453201 0x6543120 7 (by decide +kernel)
theorem n00129 : Solved ⟨8,0x28110c0a09060503,4,0x1000101160001000000000000⟩ :=
  smaller 0x76521430 0x6542310 7 (by decide +kernel)
theorem n00131 : Solved ⟨9,0x4130110c0a09060503,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00132 : Solved ⟨9,0x4230110c0a09060503,3,0x1000101100000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n00133 : Solved ⟨9,0x4430110c0a09060503,3,0x1000101000000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n00134 : Solved ⟨9,0x4830110c0a09060503,3,0x1000100000000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n00136 : Solved ⟨10,0x605030110c0a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x605030110c0a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00135 : Solved ⟨9,0x5030110c0a09060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5030110c0a09060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00136 (noneLeft _)) (by decide +kernel)
theorem n00137 : Solved ⟨9,0x6030110c0a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x6030110c0a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00130 : Solved ⟨8,0x30110c0a09060503,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x30110c0a09060503,4,0x1000101160000000000000000⟩) (includeChild 65 n00131 (includeChild 66 n00132 (includeChild 68 n00133 (includeChild 72 n00134 (includeChild 80 n00135 (includeChild 96 n00137 (noneLeft _))))))) (by decide +kernel)
theorem n00138 : Solved ⟨8,0x41110c0a09060503,4,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00139 : Solved ⟨8,0x42110c0a09060503,4,0x1000101100000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n00140 : Solved ⟨8,0x44110c0a09060503,4,0x1000101000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n00141 : Solved ⟨8,0x48110c0a09060503,4,0x1000100000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n00142 : Solved ⟨8,0x50110c0a09060503,4,0x1000000000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n00143 : Solved ⟨8,0x60110c0a09060503,4,0x0⟩ :=
  fork (s:=⟨8,0x60110c0a09060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00007 : Solved ⟨7,0x110c0a09060503,5,0x1000101160001011601140000⟩ :=
  fork (s:=⟨7,0x110c0a09060503,5,0x1000101160001011601140000⟩) (includeChild 18 n00008 (includeChild 20 n00100 (includeChild 24 n00101 (includeChild 33 n00102 (includeChild 34 n00103 (includeChild 36 n00128 (includeChild 40 n00129 (includeChild 48 n00130 (includeChild 65 n00138 (includeChild 66 n00139 (includeChild 68 n00140 (includeChild 72 n00141 (includeChild 80 n00142 (includeChild 96 n00143 (noneLeft _))))))))))))))) (by decide +kernel)
theorem n00144 : Solved ⟨7,0x120c0a09060503,5,0x1000101160001011601100000⟩ :=
  smaller 0x6534120 0x6543201 6 (by decide +kernel)
theorem n00145 : Solved ⟨7,0x140c0a09060503,5,0x1000101160001011601000000⟩ :=
  smaller 0x6453201 0x6543120 6 (by decide +kernel)
theorem n00146 : Solved ⟨7,0x180c0a09060503,5,0x1000101160001011600000000⟩ :=
  smaller 0x6521430 0x6542310 6 (by decide +kernel)
theorem n00147 : Solved ⟨7,0x210c0a09060503,5,0x1000101160001011400000000⟩ :=
  smaller 0x6543210 0x6453210 6 (by decide +kernel)
theorem n00148 : Solved ⟨7,0x220c0a09060503,5,0x1000101160001011000000000⟩ :=
  smaller 0x6543210 0x6453210 6 (by decide +kernel)
theorem n00149 : Solved ⟨7,0x240c0a09060503,5,0x1000101160001010000000000⟩ :=
  smaller 0x6543210 0x6453210 6 (by decide +kernel)
theorem n00150 : Solved ⟨7,0x280c0a09060503,5,0x1000101160001000000000000⟩ :=
  smaller 0x6543210 0x6453210 6 (by decide +kernel)
theorem n00152 : Solved ⟨8,0x41300c0a09060503,4,0x1000101140000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00153 : Solved ⟨8,0x42300c0a09060503,4,0x1000101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00154 : Solved ⟨8,0x44300c0a09060503,4,0x1000101000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00155 : Solved ⟨8,0x48300c0a09060503,4,0x1000100000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00157 : Solved ⟨9,0x6050300c0a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x6050300c0a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00156 : Solved ⟨8,0x50300c0a09060503,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50300c0a09060503,4,0x1000000000000000000000000⟩) (includeChild 96 n00157 (noneLeft _)) (by decide +kernel)
theorem n00158 : Solved ⟨8,0x60300c0a09060503,4,0x0⟩ :=
  smaller 0x76543210 0x6453210 7 (by decide +kernel)
theorem n00151 : Solved ⟨7,0x300c0a09060503,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x300c0a09060503,5,0x1000101160000000000000000⟩) (includeChild 65 n00152 (includeChild 66 n00153 (includeChild 68 n00154 (includeChild 72 n00155 (includeChild 80 n00156 (includeChild 96 n00158 (noneLeft _))))))) (by decide +kernel)
theorem n00159 : Solved ⟨7,0x410c0a09060503,5,0x1000101140000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00160 : Solved ⟨7,0x420c0a09060503,5,0x1000101100000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00161 : Solved ⟨7,0x440c0a09060503,5,0x1000101000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00162 : Solved ⟨7,0x480c0a09060503,5,0x1000100000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00163 : Solved ⟨7,0x500c0a09060503,5,0x1000000000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00164 : Solved ⟨7,0x600c0a09060503,5,0x0⟩ :=
  smaller 0x6543210 0x6453210 6 (by decide +kernel)
theorem n00006 : Solved ⟨6,0xc0a09060503,6,0x1000101160001011601160000⟩ :=
  fork (s:=⟨6,0xc0a09060503,6,0x1000101160001011601160000⟩) (includeChild 17 n00007 (includeChild 18 n00144 (includeChild 20 n00145 (includeChild 24 n00146 (includeChild 33 n00147 (includeChild 34 n00148 (includeChild 36 n00149 (includeChild 40 n00150 (includeChild 48 n00151 (includeChild 65 n00159 (includeChild 66 n00160 (includeChild 68 n00161 (includeChild 72 n00162 (includeChild 80 n00163 (includeChild 96 n00164 (noneLeft _)))))))))))))))) (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n00167 : Solved ⟨8,0x1412110a09060503,4,0x1000101160001011601000000⟩ :=
  smaller 0x43765210 0x6534210 5 (by decide +kernel)
theorem n00168 : Solved ⟨8,0x1812110a09060503,4,0x1000101160001011600000000⟩ :=
  smaller 0x76521430 0x6542310 7 (by decide +kernel)
theorem n00169 : Solved ⟨8,0x2112110a09060503,4,0x1000101160001011400000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00170 : Solved ⟨8,0x2212110a09060503,4,0x1000101160001011000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00174 : Solved ⟨11,0x4130282412110a09060503,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00175 : Solved ⟨11,0x4230282412110a09060503,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00177 : Solved ⟨12,0x484430282412110a09060503,0,0x1000100000000000000000000⟩ :=
  identify 138 0xfedcba9876504231 0x6541032 (by decide +kernel)
theorem n00178 : Solved ⟨12,0x504430282412110a09060503,0,0x1000000000000000000000000⟩ :=
  smaller 0xba8974365210 0x6534210 11 (by decide +kernel)
theorem n00179 : Solved ⟨12,0x604430282412110a09060503,0,0x0⟩ :=
  identify 81 0xfedcab6594380217 0x6431025 (by decide +kernel)
theorem n00176 : Solved ⟨11,0x4430282412110a09060503,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨11,0x4430282412110a09060503,1,0x1000101000000000000000000⟩) (includeChild 72 n00177 (includeChild 80 n00178 (includeChild 96 n00179 (noneLeft _)))) (by decide +kernel)
theorem n00180 : Solved ⟨11,0x4830282412110a09060503,1,0x1000100000000000000000000⟩ :=
  smaller 0xa9786521430 0x6542310 10 (by decide +kernel)
theorem n00181 : Solved ⟨11,0x5030282412110a09060503,1,0x1000000000000000000000000⟩ :=
  smaller 0xa8974365210 0x6534210 10 (by decide +kernel)
theorem n00182 : Solved ⟨11,0x6030282412110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6030282412110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00173 : Solved ⟨10,0x30282412110a09060503,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨10,0x30282412110a09060503,2,0x1000101160000000000000000⟩) (includeChild 65 n00174 (includeChild 66 n00175 (includeChild 68 n00176 (includeChild 72 n00180 (includeChild 80 n00181 (includeChild 96 n00182 (noneLeft _))))))) (by decide +kernel)
theorem n00183 : Solved ⟨10,0x41282412110a09060503,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00184 : Solved ⟨10,0x42282412110a09060503,2,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00187 : Solved ⟨12,0x504844282412110a09060503,0,0x1000000000000000000000000⟩ :=
  smaller 0x87ba96543210 0x5643210 9 (by decide +kernel)
theorem n00188 : Solved ⟨12,0x604844282412110a09060503,0,0x0⟩ :=
  identify 146 0xdcef65b87a943210 0x4563210 (by decide +kernel)
theorem n00186 : Solved ⟨11,0x4844282412110a09060503,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨11,0x4844282412110a09060503,1,0x1000100000000000000000000⟩) (includeChild 80 n00187 (includeChild 96 n00188 (noneLeft _))) (by decide +kernel)
theorem n00190 : Solved ⟨12,0x605044282412110a09060503,0,0x0⟩ :=
  identify 580 0xdcefa65843b79210 0x4356210 (by decide +kernel)
theorem n00189 : Solved ⟨11,0x5044282412110a09060503,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨11,0x5044282412110a09060503,1,0x1000000000000000000000000⟩) (includeChild 96 n00190 (noneLeft _)) (by decide +kernel)
theorem n00191 : Solved ⟨11,0x6044282412110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6044282412110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00185 : Solved ⟨10,0x44282412110a09060503,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x44282412110a09060503,2,0x1000101000000000000000000⟩) (includeChild 72 n00186 (includeChild 80 n00189 (includeChild 96 n00191 (noneLeft _)))) (by decide +kernel)
theorem n00192 : Solved ⟨10,0x48282412110a09060503,2,0x1000100000000000000000000⟩ :=
  smaller 0x9786521430 0x6542310 9 (by decide +kernel)
theorem n00194 : Solved ⟨11,0x6050282412110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6050282412110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00193 : Solved ⟨10,0x50282412110a09060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50282412110a09060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00194 (noneLeft _)) (by decide +kernel)
theorem n00195 : Solved ⟨10,0x60282412110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60282412110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00172 : Solved ⟨9,0x282412110a09060503,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨9,0x282412110a09060503,3,0x1000101160001000000000000⟩) (includeChild 48 n00173 (includeChild 65 n00183 (includeChild 66 n00184 (includeChild 68 n00185 (includeChild 72 n00192 (includeChild 80 n00193 (includeChild 96 n00195 (noneLeft _)))))))) (by decide +kernel)
theorem n00196 : Solved ⟨9,0x302412110a09060503,3,0x1000101160000000000000000⟩ :=
  smaller 0x874365210 0x6534210 8 (by decide +kernel)
theorem n00197 : Solved ⟨9,0x412412110a09060503,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00198 : Solved ⟨9,0x422412110a09060503,3,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00200 : Solved ⟨10,0x48442412110a09060503,2,0x1000100000000000000000000⟩ :=
  smaller 0x7986543210 0x5643210 8 (by decide +kernel)
theorem n00201 : Solved ⟨10,0x50442412110a09060503,2,0x1000000000000000000000000⟩ :=
  smaller 0x7986543210 0x5643210 8 (by decide +kernel)
theorem n00202 : Solved ⟨10,0x60442412110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60442412110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00199 : Solved ⟨9,0x442412110a09060503,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x442412110a09060503,3,0x1000101000000000000000000⟩) (includeChild 72 n00200 (includeChild 80 n00201 (includeChild 96 n00202 (noneLeft _)))) (by decide +kernel)
theorem n00204 : Solved ⟨10,0x50482412110a09060503,2,0x1000000000000000000000000⟩ :=
  smaller 0x7986521430 0x5642310 8 (by decide +kernel)
theorem n00205 : Solved ⟨10,0x60482412110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60482412110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00203 : Solved ⟨9,0x482412110a09060503,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x482412110a09060503,3,0x1000100000000000000000000⟩) (includeChild 80 n00204 (includeChild 96 n00205 (noneLeft _))) (by decide +kernel)
theorem n00206 : Solved ⟨9,0x502412110a09060503,3,0x1000000000000000000000000⟩ :=
  smaller 0x874365210 0x6534210 8 (by decide +kernel)
theorem n00207 : Solved ⟨9,0x602412110a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x602412110a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00171 : Solved ⟨8,0x2412110a09060503,4,0x1000101160001010000000000⟩ :=
  fork (s:=⟨8,0x2412110a09060503,4,0x1000101160001010000000000⟩) (includeChild 40 n00172 (includeChild 48 n00196 (includeChild 65 n00197 (includeChild 66 n00198 (includeChild 68 n00199 (includeChild 72 n00203 (includeChild 80 n00206 (includeChild 96 n00207 (noneLeft _))))))))) (by decide +kernel)
theorem n00208 : Solved ⟨8,0x2812110a09060503,4,0x1000101160001000000000000⟩ :=
  smaller 0x76521430 0x6542310 7 (by decide +kernel)
theorem n00209 : Solved ⟨8,0x3012110a09060503,4,0x1000101160000000000000000⟩ :=
  smaller 0x74365210 0x6534210 7 (by decide +kernel)
theorem n00210 : Solved ⟨8,0x4112110a09060503,4,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00211 : Solved ⟨8,0x4212110a09060503,4,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00212 : Solved ⟨8,0x4412110a09060503,4,0x1000101000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n00213 : Solved ⟨8,0x4812110a09060503,4,0x1000100000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n00214 : Solved ⟨8,0x5012110a09060503,4,0x1000000000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n00215 : Solved ⟨8,0x6012110a09060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6012110a09060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00166 : Solved ⟨7,0x12110a09060503,5,0x1000101160001011601100000⟩ :=
  fork (s:=⟨7,0x12110a09060503,5,0x1000101160001011601100000⟩) (includeChild 20 n00167 (includeChild 24 n00168 (includeChild 33 n00169 (includeChild 34 n00170 (includeChild 36 n00171 (includeChild 40 n00208 (includeChild 48 n00209 (includeChild 65 n00210 (includeChild 66 n00211 (includeChild 68 n00212 (includeChild 72 n00213 (includeChild 80 n00214 (includeChild 96 n00215 (noneLeft _)))))))))))))) (by decide +kernel)
theorem n00218 : Solved ⟨9,0x211814110a09060503,3,0x1000101160001011400000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00222 : Solved ⟨12,0x302824221814110a09060503,0,0x1000101160000000000000000⟩ :=
  identify 1 0xfedc74a36291b580 0x6324150 (by decide +kernel)
theorem n00223 : Solved ⟨12,0x412824221814110a09060503,0,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00224 : Solved ⟨12,0x422824221814110a09060503,0,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00225 : Solved ⟨12,0x442824221814110a09060503,0,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00226 : Solved ⟨12,0x482824221814110a09060503,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n00227 : Solved ⟨12,0x502824221814110a09060503,0,0x1000000000000000000000000⟩ :=
  identify 16 0xfedcba9831054726 0x6503214 (by decide +kernel)
theorem n00228 : Solved ⟨12,0x602824221814110a09060503,0,0x0⟩ :=
  smaller 0xb765a9834120 0x6453201 11 (by decide +kernel)
theorem n00221 : Solved ⟨11,0x2824221814110a09060503,1,0x1000101160001000000000000⟩ :=
  fork (s:=⟨11,0x2824221814110a09060503,1,0x1000101160001000000000000⟩) (includeChild 48 n00222 (includeChild 65 n00223 (includeChild 66 n00224 (includeChild 68 n00225 (includeChild 72 n00226 (includeChild 80 n00227 (includeChild 96 n00228 (noneLeft _)))))))) (by decide +kernel)
theorem n00229 : Solved ⟨11,0x3024221814110a09060503,1,0x1000101160000000000000000⟩ :=
  smaller 0xa8974365201 0x6534120 10 (by decide +kernel)
theorem n00230 : Solved ⟨11,0x4124221814110a09060503,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00231 : Solved ⟨11,0x4224221814110a09060503,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00232 : Solved ⟨11,0x4424221814110a09060503,1,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00234 : Solved ⟨12,0x504824221814110a09060503,0,0x1000000000000000000000000⟩ :=
  identify 74 0xdcfe89ba53017642 0x5604312 (by decide +kernel)
theorem n00235 : Solved ⟨12,0x604824221814110a09060503,0,0x0⟩ :=
  identify 858 0xfecdba5678902413 0x6451023 (by decide +kernel)
theorem n00233 : Solved ⟨11,0x4824221814110a09060503,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨11,0x4824221814110a09060503,1,0x1000100000000000000000000⟩) (includeChild 80 n00234 (includeChild 96 n00235 (noneLeft _))) (by decide +kernel)
theorem n00236 : Solved ⟨11,0x5024221814110a09060503,1,0x1000000000000000000000000⟩ :=
  smaller 0xa8974365201 0x6534120 10 (by decide +kernel)
theorem n00237 : Solved ⟨11,0x6024221814110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6024221814110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00220 : Solved ⟨10,0x24221814110a09060503,2,0x1000101160001010000000000⟩ :=
  fork (s:=⟨10,0x24221814110a09060503,2,0x1000101160001010000000000⟩) (includeChild 40 n00221 (includeChild 48 n00229 (includeChild 65 n00230 (includeChild 66 n00231 (includeChild 68 n00232 (includeChild 72 n00233 (includeChild 80 n00236 (includeChild 96 n00237 (noneLeft _))))))))) (by decide +kernel)
theorem n00238 : Solved ⟨10,0x28221814110a09060503,2,0x1000101160001000000000000⟩ :=
  smaller 0x9867521430 0x6542310 9 (by decide +kernel)
theorem n00240 : Solved ⟨11,0x4130221814110a09060503,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00241 : Solved ⟨11,0x4230221814110a09060503,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00243 : Solved ⟨12,0x484430221814110a09060503,0,0x1000100000000000000000000⟩ :=
  identify 73 0xdcfe89ba31054726 0x5603214 (by decide +kernel)
theorem n00244 : Solved ⟨12,0x504430221814110a09060503,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n00245 : Solved ⟨12,0x604430221814110a09060503,0,0x0⟩ :=
  identify 860 0xfecdba3749850162 0x6350412 (by decide +kernel)
theorem n00242 : Solved ⟨11,0x4430221814110a09060503,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨11,0x4430221814110a09060503,1,0x1000101000000000000000000⟩) (includeChild 72 n00243 (includeChild 80 n00244 (includeChild 96 n00245 (noneLeft _)))) (by decide +kernel)
theorem n00246 : Solved ⟨11,0x4830221814110a09060503,1,0x1000100000000000000000000⟩ :=
  smaller 0xa9867521430 0x6542310 10 (by decide +kernel)
theorem n00247 : Solved ⟨11,0x5030221814110a09060503,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n00248 : Solved ⟨11,0x6030221814110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6030221814110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00239 : Solved ⟨10,0x30221814110a09060503,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨10,0x30221814110a09060503,2,0x1000101160000000000000000⟩) (includeChild 65 n00240 (includeChild 66 n00241 (includeChild 68 n00242 (includeChild 72 n00246 (includeChild 80 n00247 (includeChild 96 n00248 (noneLeft _))))))) (by decide +kernel)
theorem n00249 : Solved ⟨10,0x41221814110a09060503,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00250 : Solved ⟨10,0x42221814110a09060503,2,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00252 : Solved ⟨11,0x4844221814110a09060503,1,0x1000100000000000000000000⟩ :=
  smaller 0x8a974365201 0x5634120 9 (by decide +kernel)
theorem n00253 : Solved ⟨11,0x5044221814110a09060503,1,0x1000000000000000000000000⟩ :=
  smaller 0x8a974365201 0x5634120 9 (by decide +kernel)
theorem n00254 : Solved ⟨11,0x6044221814110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6044221814110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00251 : Solved ⟨10,0x44221814110a09060503,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x44221814110a09060503,2,0x1000101000000000000000000⟩) (includeChild 72 n00252 (includeChild 80 n00253 (includeChild 96 n00254 (noneLeft _)))) (by decide +kernel)
theorem n00255 : Solved ⟨10,0x48221814110a09060503,2,0x1000100000000000000000000⟩ :=
  smaller 0x9867521430 0x6542310 9 (by decide +kernel)
theorem n00257 : Solved ⟨11,0x6050221814110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6050221814110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00256 : Solved ⟨10,0x50221814110a09060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50221814110a09060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00257 (noneLeft _)) (by decide +kernel)
theorem n00258 : Solved ⟨10,0x60221814110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60221814110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00219 : Solved ⟨9,0x221814110a09060503,3,0x1000101160001011000000000⟩ :=
  fork (s:=⟨9,0x221814110a09060503,3,0x1000101160001011000000000⟩) (includeChild 36 n00220 (includeChild 40 n00238 (includeChild 48 n00239 (includeChild 65 n00249 (includeChild 66 n00250 (includeChild 68 n00251 (includeChild 72 n00255 (includeChild 80 n00256 (includeChild 96 n00258 (noneLeft _)))))))))) (by decide +kernel)
theorem n00259 : Solved ⟨9,0x241814110a09060503,3,0x1000101160001010000000000⟩ :=
  smaller 0x874365201 0x6534120 8 (by decide +kernel)
theorem n00260 : Solved ⟨9,0x281814110a09060503,3,0x1000101160001000000000000⟩ :=
  smaller 0x867521430 0x6542310 8 (by decide +kernel)
theorem n00261 : Solved ⟨9,0x301814110a09060503,3,0x1000101160000000000000000⟩ :=
  smaller 0x874365201 0x6534120 8 (by decide +kernel)
theorem n00262 : Solved ⟨9,0x411814110a09060503,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00263 : Solved ⟨9,0x421814110a09060503,3,0x1000101100000000000000000⟩ :=
  smaller 0x876543210 0x5643210 8 (by decide +kernel)
theorem n00264 : Solved ⟨9,0x441814110a09060503,3,0x1000101000000000000000000⟩ :=
  smaller 0x876543210 0x5643210 8 (by decide +kernel)
theorem n00265 : Solved ⟨9,0x481814110a09060503,3,0x1000100000000000000000000⟩ :=
  smaller 0x876543210 0x5643210 8 (by decide +kernel)
theorem n00266 : Solved ⟨9,0x501814110a09060503,3,0x1000000000000000000000000⟩ :=
  smaller 0x876543210 0x5643210 8 (by decide +kernel)
theorem n00267 : Solved ⟨9,0x601814110a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x601814110a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00217 : Solved ⟨8,0x1814110a09060503,4,0x1000101160001011600000000⟩ :=
  fork (s:=⟨8,0x1814110a09060503,4,0x1000101160001011600000000⟩) (includeChild 33 n00218 (includeChild 34 n00219 (includeChild 36 n00259 (includeChild 40 n00260 (includeChild 48 n00261 (includeChild 65 n00262 (includeChild 66 n00263 (includeChild 68 n00264 (includeChild 72 n00265 (includeChild 80 n00266 (includeChild 96 n00267 (noneLeft _)))))))))))) (by decide +kernel)
theorem n00268 : Solved ⟨8,0x2114110a09060503,4,0x1000101160001011400000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00271 : Solved ⟨10,0x28242214110a09060503,2,0x1000101160001000000000000⟩ :=
  smaller 0x6598734120 0x6453201 7 (by decide +kernel)
theorem n00272 : Solved ⟨10,0x30242214110a09060503,2,0x1000101160000000000000000⟩ :=
  smaller 0x9784365201 0x6534120 9 (by decide +kernel)
theorem n00273 : Solved ⟨10,0x41242214110a09060503,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00274 : Solved ⟨10,0x42242214110a09060503,2,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00275 : Solved ⟨10,0x44242214110a09060503,2,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00278 : Solved ⟨12,0x605048242214110a09060503,0,0x0⟩ :=
  identify 578 0xcdef943a65b87210 0x3456210 (by decide +kernel)
theorem n00277 : Solved ⟨11,0x5048242214110a09060503,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨11,0x5048242214110a09060503,1,0x1000000000000000000000000⟩) (includeChild 96 n00278 (noneLeft _)) (by decide +kernel)
theorem n00279 : Solved ⟨11,0x6048242214110a09060503,1,0x0⟩ :=
  smaller 0xa9658734120 0x6453201 10 (by decide +kernel)
theorem n00276 : Solved ⟨10,0x48242214110a09060503,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x48242214110a09060503,2,0x1000100000000000000000000⟩) (includeChild 80 n00277 (includeChild 96 n00279 (noneLeft _))) (by decide +kernel)
theorem n00280 : Solved ⟨10,0x50242214110a09060503,2,0x1000000000000000000000000⟩ :=
  smaller 0x9784365201 0x6534120 9 (by decide +kernel)
theorem n00281 : Solved ⟨10,0x60242214110a09060503,2,0x0⟩ :=
  smaller 0x9658734120 0x6453201 9 (by decide +kernel)
theorem n00270 : Solved ⟨9,0x242214110a09060503,3,0x1000101160001010000000000⟩ :=
  fork (s:=⟨9,0x242214110a09060503,3,0x1000101160001010000000000⟩) (includeChild 40 n00271 (includeChild 48 n00272 (includeChild 65 n00273 (includeChild 66 n00274 (includeChild 68 n00275 (includeChild 72 n00276 (includeChild 80 n00280 (includeChild 96 n00281 (noneLeft _))))))))) (by decide +kernel)
theorem n00284 : Solved ⟨11,0x4130282214110a09060503,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00285 : Solved ⟨11,0x4230282214110a09060503,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00287 : Solved ⟨12,0x484430282214110a09060503,0,0x1000100000000000000000000⟩ :=
  identify 142 0xfecdba9567804231 0x6451032 (by decide +kernel)
theorem n00288 : Solved ⟨12,0x504430282214110a09060503,0,0x1000000000000000000000000⟩ :=
  identify 143 0xfedcab8793401526 0x6530124 (by decide +kernel)
theorem n00289 : Solved ⟨12,0x604430282214110a09060503,0,0x0⟩ :=
  identify 53 0xfedcab5694380271 0x6431025 (by decide +kernel)
theorem n00286 : Solved ⟨11,0x4430282214110a09060503,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨11,0x4430282214110a09060503,1,0x1000101000000000000000000⟩) (includeChild 72 n00287 (includeChild 80 n00288 (includeChild 96 n00289 (noneLeft _)))) (by decide +kernel)
theorem n00290 : Solved ⟨11,0x4830282214110a09060503,1,0x1000100000000000000000000⟩ :=
  smaller 0xa9658712340 0x6452301 10 (by decide +kernel)
theorem n00292 : Solved ⟨12,0x605030282214110a09060503,0,0x0⟩ :=
  identify 84 0xfedcab4382160759 0x6321045 (by decide +kernel)
theorem n00291 : Solved ⟨11,0x5030282214110a09060503,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨11,0x5030282214110a09060503,1,0x1000000000000000000000000⟩) (includeChild 96 n00292 (noneLeft _)) (by decide +kernel)
theorem n00293 : Solved ⟨11,0x6030282214110a09060503,1,0x0⟩ :=
  smaller 0xa9658712340 0x6452301 10 (by decide +kernel)
theorem n00283 : Solved ⟨10,0x30282214110a09060503,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨10,0x30282214110a09060503,2,0x1000101160000000000000000⟩) (includeChild 65 n00284 (includeChild 66 n00285 (includeChild 68 n00286 (includeChild 72 n00290 (includeChild 80 n00291 (includeChild 96 n00293 (noneLeft _))))))) (by decide +kernel)
theorem n00294 : Solved ⟨10,0x41282214110a09060503,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00295 : Solved ⟨10,0x42282214110a09060503,2,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00298 : Solved ⟨12,0x504844282214110a09060503,0,0x1000000000000000000000000⟩ :=
  smaller 0x87ab94365201 0x5634120 9 (by decide +kernel)
theorem n00299 : Solved ⟨12,0x604844282214110a09060503,0,0x0⟩ :=
  smaller 0xb9a658712340 0x6452301 11 (by decide +kernel)
theorem n00297 : Solved ⟨11,0x4844282214110a09060503,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨11,0x4844282214110a09060503,1,0x1000100000000000000000000⟩) (includeChild 80 n00298 (includeChild 96 n00299 (noneLeft _))) (by decide +kernel)
theorem n00301 : Solved ⟨12,0x605044282214110a09060503,0,0x0⟩ :=
  identify 583 0xcdfe843a65b97210 0x3465210 (by decide +kernel)
theorem n00300 : Solved ⟨11,0x5044282214110a09060503,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨11,0x5044282214110a09060503,1,0x1000000000000000000000000⟩) (includeChild 96 n00301 (noneLeft _)) (by decide +kernel)
theorem n00302 : Solved ⟨11,0x6044282214110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6044282214110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00296 : Solved ⟨10,0x44282214110a09060503,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x44282214110a09060503,2,0x1000101000000000000000000⟩) (includeChild 72 n00297 (includeChild 80 n00300 (includeChild 96 n00302 (noneLeft _)))) (by decide +kernel)
theorem n00303 : Solved ⟨10,0x48282214110a09060503,2,0x1000100000000000000000000⟩ :=
  smaller 0x9658712340 0x6452301 9 (by decide +kernel)
theorem n00305 : Solved ⟨11,0x6050282214110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6050282214110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00304 : Solved ⟨10,0x50282214110a09060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50282214110a09060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00305 (noneLeft _)) (by decide +kernel)
theorem n00306 : Solved ⟨10,0x60282214110a09060503,2,0x0⟩ :=
  smaller 0x9658712340 0x6452301 9 (by decide +kernel)
theorem n00282 : Solved ⟨9,0x282214110a09060503,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨9,0x282214110a09060503,3,0x1000101160001000000000000⟩) (includeChild 48 n00283 (includeChild 65 n00294 (includeChild 66 n00295 (includeChild 68 n00296 (includeChild 72 n00303 (includeChild 80 n00304 (includeChild 96 n00306 (noneLeft _)))))))) (by decide +kernel)
theorem n00308 : Solved ⟨10,0x41302214110a09060503,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00309 : Solved ⟨10,0x42302214110a09060503,2,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00312 : Solved ⟨12,0x504844302214110a09060503,0,0x1000000000000000000000000⟩ :=
  smaller 0x87ab94365201 0x5634120 8 (by decide +kernel)
theorem n00313 : Solved ⟨12,0x604844302214110a09060503,0,0x0⟩ :=
  identify 582 0xcdefa43865b79210 0x3456210 (by decide +kernel)
theorem n00311 : Solved ⟨11,0x4844302214110a09060503,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨11,0x4844302214110a09060503,1,0x1000100000000000000000000⟩) (includeChild 80 n00312 (includeChild 96 n00313 (noneLeft _))) (by decide +kernel)
theorem n00314 : Solved ⟨11,0x5044302214110a09060503,1,0x1000000000000000000000000⟩ :=
  smaller 0x87a94365201 0x5634120 8 (by decide +kernel)
theorem n00315 : Solved ⟨11,0x6044302214110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6044302214110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00310 : Solved ⟨10,0x44302214110a09060503,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x44302214110a09060503,2,0x1000101000000000000000000⟩) (includeChild 72 n00311 (includeChild 80 n00314 (includeChild 96 n00315 (noneLeft _)))) (by decide +kernel)
theorem n00318 : Solved ⟨12,0x605048302214110a09060503,0,0x0⟩ :=
  identify 278 0xcedf162b87934a50 0x2536041 (by decide +kernel)
theorem n00317 : Solved ⟨11,0x5048302214110a09060503,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨11,0x5048302214110a09060503,1,0x1000000000000000000000000⟩) (includeChild 96 n00318 (noneLeft _)) (by decide +kernel)
theorem n00319 : Solved ⟨11,0x6048302214110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6048302214110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00316 : Solved ⟨10,0x48302214110a09060503,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x48302214110a09060503,2,0x1000100000000000000000000⟩) (includeChild 80 n00317 (includeChild 96 n00319 (noneLeft _))) (by decide +kernel)
theorem n00321 : Solved ⟨11,0x6050302214110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6050302214110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00320 : Solved ⟨10,0x50302214110a09060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50302214110a09060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00321 (noneLeft _)) (by decide +kernel)
theorem n00322 : Solved ⟨10,0x60302214110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60302214110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00307 : Solved ⟨9,0x302214110a09060503,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x302214110a09060503,3,0x1000101160000000000000000⟩) (includeChild 65 n00308 (includeChild 66 n00309 (includeChild 68 n00310 (includeChild 72 n00316 (includeChild 80 n00320 (includeChild 96 n00322 (noneLeft _))))))) (by decide +kernel)
theorem n00323 : Solved ⟨9,0x412214110a09060503,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00324 : Solved ⟨9,0x422214110a09060503,3,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00326 : Solved ⟨10,0x48442214110a09060503,2,0x1000100000000000000000000⟩ :=
  smaller 0x7984365201 0x5634120 8 (by decide +kernel)
theorem n00327 : Solved ⟨10,0x50442214110a09060503,2,0x1000000000000000000000000⟩ :=
  smaller 0x7984365201 0x5634120 8 (by decide +kernel)
theorem n00328 : Solved ⟨10,0x60442214110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60442214110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00325 : Solved ⟨9,0x442214110a09060503,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x442214110a09060503,3,0x1000101000000000000000000⟩) (includeChild 72 n00326 (includeChild 80 n00327 (includeChild 96 n00328 (noneLeft _)))) (by decide +kernel)
theorem n00331 : Solved ⟨11,0x6050482214110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6050482214110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00330 : Solved ⟨10,0x50482214110a09060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50482214110a09060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00331 (noneLeft _)) (by decide +kernel)
theorem n00332 : Solved ⟨10,0x60482214110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60482214110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00329 : Solved ⟨9,0x482214110a09060503,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x482214110a09060503,3,0x1000100000000000000000000⟩) (includeChild 80 n00330 (includeChild 96 n00332 (noneLeft _))) (by decide +kernel)
theorem n00334 : Solved ⟨10,0x60502214110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60502214110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00333 : Solved ⟨9,0x502214110a09060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x502214110a09060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00334 (noneLeft _)) (by decide +kernel)
theorem n00335 : Solved ⟨9,0x602214110a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x602214110a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00269 : Solved ⟨8,0x2214110a09060503,4,0x1000101160001011000000000⟩ :=
  fork (s:=⟨8,0x2214110a09060503,4,0x1000101160001011000000000⟩) (includeChild 36 n00270 (includeChild 40 n00282 (includeChild 48 n00307 (includeChild 65 n00323 (includeChild 66 n00324 (includeChild 68 n00325 (includeChild 72 n00329 (includeChild 80 n00333 (includeChild 96 n00335 (noneLeft _)))))))))) (by decide +kernel)
theorem n00336 : Solved ⟨8,0x2414110a09060503,4,0x1000101160001010000000000⟩ :=
  smaller 0x74365201 0x6534120 7 (by decide +kernel)
theorem n00339 : Solved ⟨10,0x41302814110a09060503,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00340 : Solved ⟨10,0x42302814110a09060503,2,0x1000101100000000000000000⟩ :=
  smaller 0x8796543210 0x5643210 7 (by decide +kernel)
theorem n00341 : Solved ⟨10,0x44302814110a09060503,2,0x1000101000000000000000000⟩ :=
  smaller 0x8796543210 0x5643210 7 (by decide +kernel)
theorem n00344 : Solved ⟨12,0x605048302814110a09060503,0,0x0⟩ :=
  identify 581 0xdefc216b789a4035 0x2561304 (by decide +kernel)
theorem n00343 : Solved ⟨11,0x5048302814110a09060503,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨11,0x5048302814110a09060503,1,0x1000000000000000000000000⟩) (includeChild 96 n00344 (noneLeft _)) (by decide +kernel)
theorem n00345 : Solved ⟨11,0x6048302814110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6048302814110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00342 : Solved ⟨10,0x48302814110a09060503,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x48302814110a09060503,2,0x1000100000000000000000000⟩) (includeChild 80 n00343 (includeChild 96 n00345 (noneLeft _))) (by decide +kernel)
theorem n00346 : Solved ⟨10,0x50302814110a09060503,2,0x1000000000000000000000000⟩ :=
  smaller 0x9784365201 0x6534120 9 (by decide +kernel)
theorem n00347 : Solved ⟨10,0x60302814110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60302814110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00338 : Solved ⟨9,0x302814110a09060503,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x302814110a09060503,3,0x1000101160000000000000000⟩) (includeChild 65 n00339 (includeChild 66 n00340 (includeChild 68 n00341 (includeChild 72 n00342 (includeChild 80 n00346 (includeChild 96 n00347 (noneLeft _))))))) (by decide +kernel)
theorem n00348 : Solved ⟨9,0x412814110a09060503,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00349 : Solved ⟨9,0x422814110a09060503,3,0x1000101100000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n00350 : Solved ⟨9,0x442814110a09060503,3,0x1000101000000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n00352 : Solved ⟨10,0x50482814110a09060503,2,0x1000000000000000000000000⟩ :=
  smaller 0x7986543210 0x5643210 8 (by decide +kernel)
theorem n00353 : Solved ⟨10,0x60482814110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60482814110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00351 : Solved ⟨9,0x482814110a09060503,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x482814110a09060503,3,0x1000100000000000000000000⟩) (includeChild 80 n00352 (includeChild 96 n00353 (noneLeft _))) (by decide +kernel)
theorem n00355 : Solved ⟨10,0x60502814110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60502814110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00354 : Solved ⟨9,0x502814110a09060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x502814110a09060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00355 (noneLeft _)) (by decide +kernel)
theorem n00356 : Solved ⟨9,0x602814110a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x602814110a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00337 : Solved ⟨8,0x2814110a09060503,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨8,0x2814110a09060503,4,0x1000101160001000000000000⟩) (includeChild 48 n00338 (includeChild 65 n00348 (includeChild 66 n00349 (includeChild 68 n00350 (includeChild 72 n00351 (includeChild 80 n00354 (includeChild 96 n00356 (noneLeft _)))))))) (by decide +kernel)
theorem n00357 : Solved ⟨8,0x3014110a09060503,4,0x1000101160000000000000000⟩ :=
  smaller 0x74365201 0x6534120 7 (by decide +kernel)
theorem n00358 : Solved ⟨8,0x4114110a09060503,4,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00359 : Solved ⟨8,0x4214110a09060503,4,0x1000101100000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n00360 : Solved ⟨8,0x4414110a09060503,4,0x1000101000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n00361 : Solved ⟨8,0x4814110a09060503,4,0x1000100000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n00362 : Solved ⟨8,0x5014110a09060503,4,0x1000000000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n00363 : Solved ⟨8,0x6014110a09060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6014110a09060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00216 : Solved ⟨7,0x14110a09060503,5,0x1000101160001011601000000⟩ :=
  fork (s:=⟨7,0x14110a09060503,5,0x1000101160001011601000000⟩) (includeChild 24 n00217 (includeChild 33 n00268 (includeChild 34 n00269 (includeChild 36 n00336 (includeChild 40 n00337 (includeChild 48 n00357 (includeChild 65 n00358 (includeChild 66 n00359 (includeChild 68 n00360 (includeChild 72 n00361 (includeChild 80 n00362 (includeChild 96 n00363 (noneLeft _))))))))))))) (by decide +kernel)
theorem n00364 : Solved ⟨7,0x18110a09060503,5,0x1000101160001011600000000⟩ :=
  smaller 0x6521430 0x6542310 6 (by decide +kernel)
theorem n00365 : Solved ⟨7,0x21110a09060503,5,0x1000101160001011400000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00367 : Solved ⟨8,0x2422110a09060503,4,0x1000101160001010000000000⟩ :=
  smaller 0x57634120 0x6453201 6 (by decide +kernel)
theorem n00368 : Solved ⟨8,0x2822110a09060503,4,0x1000101160001000000000000⟩ :=
  smaller 0x76521430 0x6542310 7 (by decide +kernel)
theorem n00370 : Solved ⟨9,0x413022110a09060503,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00371 : Solved ⟨9,0x423022110a09060503,3,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00375 : Solved ⟨12,0x605048443022110a09060503,0,0x0⟩ :=
  identify 273 0xdcef43921875a6b0 0x3245106 (by decide +kernel)
theorem n00374 : Solved ⟨11,0x5048443022110a09060503,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨11,0x5048443022110a09060503,1,0x1000000000000000000000000⟩) (includeChild 96 n00375 (noneLeft _)) (by decide +kernel)
theorem n00376 : Solved ⟨11,0x6048443022110a09060503,1,0x0⟩ :=
  smaller 0xa9875634120 0x6453201 10 (by decide +kernel)
theorem n00373 : Solved ⟨10,0x48443022110a09060503,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x48443022110a09060503,2,0x1000100000000000000000000⟩) (includeChild 80 n00374 (includeChild 96 n00376 (noneLeft _))) (by decide +kernel)
theorem n00378 : Solved ⟨11,0x6050443022110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6050443022110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00377 : Solved ⟨10,0x50443022110a09060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50443022110a09060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00378 (noneLeft _)) (by decide +kernel)
theorem n00379 : Solved ⟨10,0x60443022110a09060503,2,0x0⟩ :=
  smaller 0x9875634120 0x6453201 9 (by decide +kernel)
theorem n00372 : Solved ⟨9,0x443022110a09060503,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x443022110a09060503,3,0x1000101000000000000000000⟩) (includeChild 72 n00373 (includeChild 80 n00377 (includeChild 96 n00379 (noneLeft _)))) (by decide +kernel)
theorem n00380 : Solved ⟨9,0x483022110a09060503,3,0x1000100000000000000000000⟩ :=
  smaller 0x876521430 0x6542310 8 (by decide +kernel)
theorem n00382 : Solved ⟨10,0x60503022110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60503022110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00381 : Solved ⟨9,0x503022110a09060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x503022110a09060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00382 (noneLeft _)) (by decide +kernel)
theorem n00383 : Solved ⟨9,0x603022110a09060503,3,0x0⟩ :=
  smaller 0x875634120 0x6453201 8 (by decide +kernel)
theorem n00369 : Solved ⟨8,0x3022110a09060503,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x3022110a09060503,4,0x1000101160000000000000000⟩) (includeChild 65 n00370 (includeChild 66 n00371 (includeChild 68 n00372 (includeChild 72 n00380 (includeChild 80 n00381 (includeChild 96 n00383 (noneLeft _))))))) (by decide +kernel)
theorem n00384 : Solved ⟨8,0x4122110a09060503,4,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00385 : Solved ⟨8,0x4222110a09060503,4,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n00389 : Solved ⟨11,0x6050484422110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6050484422110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00388 : Solved ⟨10,0x50484422110a09060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50484422110a09060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00389 (noneLeft _)) (by decide +kernel)
theorem n00390 : Solved ⟨10,0x60484422110a09060503,2,0x0⟩ :=
  smaller 0x9875634120 0x6453201 9 (by decide +kernel)
theorem n00387 : Solved ⟨9,0x484422110a09060503,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x484422110a09060503,3,0x1000100000000000000000000⟩) (includeChild 80 n00388 (includeChild 96 n00390 (noneLeft _))) (by decide +kernel)
theorem n00392 : Solved ⟨10,0x60504422110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60504422110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00391 : Solved ⟨9,0x504422110a09060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504422110a09060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00392 (noneLeft _)) (by decide +kernel)
theorem n00393 : Solved ⟨9,0x604422110a09060503,3,0x0⟩ :=
  smaller 0x875634120 0x6453201 8 (by decide +kernel)
theorem n00386 : Solved ⟨8,0x4422110a09060503,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x4422110a09060503,4,0x1000101000000000000000000⟩) (includeChild 72 n00387 (includeChild 80 n00391 (includeChild 96 n00393 (noneLeft _)))) (by decide +kernel)
theorem n00394 : Solved ⟨8,0x4822110a09060503,4,0x1000100000000000000000000⟩ :=
  smaller 0x76521430 0x6542310 7 (by decide +kernel)
theorem n00396 : Solved ⟨9,0x605022110a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x605022110a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00395 : Solved ⟨8,0x5022110a09060503,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5022110a09060503,4,0x1000000000000000000000000⟩) (includeChild 96 n00396 (noneLeft _)) (by decide +kernel)
theorem n00397 : Solved ⟨8,0x6022110a09060503,4,0x0⟩ :=
  smaller 0x75634120 0x6453201 7 (by decide +kernel)
theorem n00366 : Solved ⟨7,0x22110a09060503,5,0x1000101160001011000000000⟩ :=
  fork (s:=⟨7,0x22110a09060503,5,0x1000101160001011000000000⟩) (includeChild 36 n00367 (includeChild 40 n00368 (includeChild 48 n00369 (includeChild 65 n00384 (includeChild 66 n00385 (includeChild 68 n00386 (includeChild 72 n00394 (includeChild 80 n00395 (includeChild 96 n00397 (noneLeft _)))))))))) (by decide +kernel)
theorem n00401 : Solved ⟨10,0x41302824110a09060503,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00402 : Solved ⟨10,0x42302824110a09060503,2,0x1000101100000000000000000⟩ :=
  smaller 0x8769543210 0x5643210 6 (by decide +kernel)
theorem n00405 : Solved ⟨12,0x504844302824110a09060503,0,0x1000000000000000000000000⟩ :=
  identify 277 0xcefd042876ba9531 0x1564032 (by decide +kernel)
theorem n00406 : Solved ⟨12,0x604844302824110a09060503,0,0x0⟩ :=
  identify 82 0xedcf85420a9b7361 0x4163250 (by decide +kernel)
theorem n00404 : Solved ⟨11,0x4844302824110a09060503,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨11,0x4844302824110a09060503,1,0x1000100000000000000000000⟩) (includeChild 80 n00405 (includeChild 96 n00406 (noneLeft _))) (by decide +kernel)
theorem n00408 : Solved ⟨12,0x605044302824110a09060503,0,0x0⟩ :=
  identify 579 0xedcfa85473209b61 0x4316250 (by decide +kernel)
theorem n00407 : Solved ⟨11,0x5044302824110a09060503,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨11,0x5044302824110a09060503,1,0x1000000000000000000000000⟩) (includeChild 96 n00408 (noneLeft _)) (by decide +kernel)
theorem n00409 : Solved ⟨11,0x6044302824110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6044302824110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00403 : Solved ⟨10,0x44302824110a09060503,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x44302824110a09060503,2,0x1000101000000000000000000⟩) (includeChild 72 n00404 (includeChild 80 n00407 (includeChild 96 n00409 (noneLeft _)))) (by decide +kernel)
theorem n00410 : Solved ⟨10,0x48302824110a09060503,2,0x1000100000000000000000000⟩ :=
  smaller 0x9867521430 0x6542310 9 (by decide +kernel)
theorem n00412 : Solved ⟨11,0x6050302824110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6050302824110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00411 : Solved ⟨10,0x50302824110a09060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50302824110a09060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00412 (noneLeft _)) (by decide +kernel)
theorem n00413 : Solved ⟨10,0x60302824110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60302824110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00400 : Solved ⟨9,0x302824110a09060503,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x302824110a09060503,3,0x1000101160000000000000000⟩) (includeChild 65 n00401 (includeChild 66 n00402 (includeChild 68 n00403 (includeChild 72 n00410 (includeChild 80 n00411 (includeChild 96 n00413 (noneLeft _))))))) (by decide +kernel)
theorem n00414 : Solved ⟨9,0x412824110a09060503,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00415 : Solved ⟨9,0x422824110a09060503,3,0x1000101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n00418 : Solved ⟨11,0x5048442824110a09060503,1,0x1000000000000000000000000⟩ :=
  smaller 0x76a98543210 0x5643210 8 (by decide +kernel)
theorem n00419 : Solved ⟨11,0x6048442824110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6048442824110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00417 : Solved ⟨10,0x48442824110a09060503,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x48442824110a09060503,2,0x1000100000000000000000000⟩) (includeChild 80 n00418 (includeChild 96 n00419 (noneLeft _))) (by decide +kernel)
theorem n00421 : Solved ⟨11,0x6050442824110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6050442824110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00420 : Solved ⟨10,0x50442824110a09060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50442824110a09060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00421 (noneLeft _)) (by decide +kernel)
theorem n00422 : Solved ⟨10,0x60442824110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60442824110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00416 : Solved ⟨9,0x442824110a09060503,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x442824110a09060503,3,0x1000101000000000000000000⟩) (includeChild 72 n00417 (includeChild 80 n00420 (includeChild 96 n00422 (noneLeft _)))) (by decide +kernel)
theorem n00423 : Solved ⟨9,0x482824110a09060503,3,0x1000100000000000000000000⟩ :=
  smaller 0x867521430 0x6542310 8 (by decide +kernel)
theorem n00425 : Solved ⟨10,0x60502824110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60502824110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00424 : Solved ⟨9,0x502824110a09060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x502824110a09060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00425 (noneLeft _)) (by decide +kernel)
theorem n00426 : Solved ⟨9,0x602824110a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x602824110a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00399 : Solved ⟨8,0x2824110a09060503,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨8,0x2824110a09060503,4,0x1000101160001000000000000⟩) (includeChild 48 n00400 (includeChild 65 n00414 (includeChild 66 n00415 (includeChild 68 n00416 (includeChild 72 n00423 (includeChild 80 n00424 (includeChild 96 n00426 (noneLeft _)))))))) (by decide +kernel)
theorem n00428 : Solved ⟨9,0x413024110a09060503,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00429 : Solved ⟨9,0x423024110a09060503,3,0x1000101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n00431 : Solved ⟨10,0x48443024110a09060503,2,0x1000100000000000000000000⟩ :=
  smaller 0x7698543210 0x5643210 7 (by decide +kernel)
theorem n00433 : Solved ⟨11,0x6050443024110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6050443024110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00432 : Solved ⟨10,0x50443024110a09060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50443024110a09060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00433 (noneLeft _)) (by decide +kernel)
theorem n00434 : Solved ⟨10,0x60443024110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60443024110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00430 : Solved ⟨9,0x443024110a09060503,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x443024110a09060503,3,0x1000101000000000000000000⟩) (includeChild 72 n00431 (includeChild 80 n00432 (includeChild 96 n00434 (noneLeft _)))) (by decide +kernel)
theorem n00437 : Solved ⟨11,0x6050483024110a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6050483024110a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00436 : Solved ⟨10,0x50483024110a09060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50483024110a09060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00437 (noneLeft _)) (by decide +kernel)
theorem n00438 : Solved ⟨10,0x60483024110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60483024110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00435 : Solved ⟨9,0x483024110a09060503,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x483024110a09060503,3,0x1000100000000000000000000⟩) (includeChild 80 n00436 (includeChild 96 n00438 (noneLeft _))) (by decide +kernel)
theorem n00440 : Solved ⟨10,0x60503024110a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60503024110a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00439 : Solved ⟨9,0x503024110a09060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x503024110a09060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00440 (noneLeft _)) (by decide +kernel)
theorem n00441 : Solved ⟨9,0x603024110a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x603024110a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00427 : Solved ⟨8,0x3024110a09060503,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x3024110a09060503,4,0x1000101160000000000000000⟩) (includeChild 65 n00428 (includeChild 66 n00429 (includeChild 68 n00430 (includeChild 72 n00435 (includeChild 80 n00439 (includeChild 96 n00441 (noneLeft _))))))) (by decide +kernel)
theorem n00442 : Solved ⟨8,0x4124110a09060503,4,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00443 : Solved ⟨8,0x4224110a09060503,4,0x1000101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00445 : Solved ⟨9,0x484424110a09060503,3,0x1000100000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n00446 : Solved ⟨9,0x504424110a09060503,3,0x1000000000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n00447 : Solved ⟨9,0x604424110a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x604424110a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00444 : Solved ⟨8,0x4424110a09060503,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x4424110a09060503,4,0x1000101000000000000000000⟩) (includeChild 72 n00445 (includeChild 80 n00446 (includeChild 96 n00447 (noneLeft _)))) (by decide +kernel)
theorem n00449 : Solved ⟨9,0x504824110a09060503,3,0x1000000000000000000000000⟩ :=
  smaller 0x687521430 0x5642310 7 (by decide +kernel)
theorem n00450 : Solved ⟨9,0x604824110a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x604824110a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00448 : Solved ⟨8,0x4824110a09060503,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4824110a09060503,4,0x1000100000000000000000000⟩) (includeChild 80 n00449 (includeChild 96 n00450 (noneLeft _))) (by decide +kernel)
theorem n00452 : Solved ⟨9,0x605024110a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x605024110a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00451 : Solved ⟨8,0x5024110a09060503,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5024110a09060503,4,0x1000000000000000000000000⟩) (includeChild 96 n00452 (noneLeft _)) (by decide +kernel)
theorem n00453 : Solved ⟨8,0x6024110a09060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6024110a09060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00398 : Solved ⟨7,0x24110a09060503,5,0x1000101160001010000000000⟩ :=
  fork (s:=⟨7,0x24110a09060503,5,0x1000101160001010000000000⟩) (includeChild 40 n00399 (includeChild 48 n00427 (includeChild 65 n00442 (includeChild 66 n00443 (includeChild 68 n00444 (includeChild 72 n00448 (includeChild 80 n00451 (includeChild 96 n00453 (noneLeft _))))))))) (by decide +kernel)
theorem n00454 : Solved ⟨7,0x28110a09060503,5,0x1000101160001000000000000⟩ :=
  smaller 0x6521430 0x6542310 6 (by decide +kernel)
theorem n00456 : Solved ⟨8,0x4130110a09060503,4,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00457 : Solved ⟨8,0x4230110a09060503,4,0x1000101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00458 : Solved ⟨8,0x4430110a09060503,4,0x1000101000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00459 : Solved ⟨8,0x4830110a09060503,4,0x1000100000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00461 : Solved ⟨9,0x605030110a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x605030110a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00460 : Solved ⟨8,0x5030110a09060503,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5030110a09060503,4,0x1000000000000000000000000⟩) (includeChild 96 n00461 (noneLeft _)) (by decide +kernel)
theorem n00462 : Solved ⟨8,0x6030110a09060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6030110a09060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00455 : Solved ⟨7,0x30110a09060503,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x30110a09060503,5,0x1000101160000000000000000⟩) (includeChild 65 n00456 (includeChild 66 n00457 (includeChild 68 n00458 (includeChild 72 n00459 (includeChild 80 n00460 (includeChild 96 n00462 (noneLeft _))))))) (by decide +kernel)
theorem n00463 : Solved ⟨7,0x41110a09060503,5,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00464 : Solved ⟨7,0x42110a09060503,5,0x1000101100000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00465 : Solved ⟨7,0x44110a09060503,5,0x1000101000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00466 : Solved ⟨7,0x48110a09060503,5,0x1000100000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00467 : Solved ⟨7,0x50110a09060503,5,0x1000000000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00468 : Solved ⟨7,0x60110a09060503,5,0x0⟩ :=
  fork (s:=⟨7,0x60110a09060503,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00165 : Solved ⟨6,0x110a09060503,6,0x1000101160001011601140000⟩ :=
  fork (s:=⟨6,0x110a09060503,6,0x1000101160001011601140000⟩) (includeChild 18 n00166 (includeChild 20 n00216 (includeChild 24 n00364 (includeChild 33 n00365 (includeChild 34 n00366 (includeChild 36 n00398 (includeChild 40 n00454 (includeChild 48 n00455 (includeChild 65 n00463 (includeChild 66 n00464 (includeChild 68 n00465 (includeChild 72 n00466 (includeChild 80 n00467 (includeChild 96 n00468 (noneLeft _))))))))))))))) (by decide +kernel)
theorem n00469 : Solved ⟨6,0x120a09060503,6,0x1000101160001011601100000⟩ :=
  smaller 0x534120 0x6543201 5 (by decide +kernel)
theorem n00472 : Solved ⟨8,0x2118140a09060503,4,0x1000101160001011400000000⟩ :=
  smaller 0x65743210 0x6453210 5 (by decide +kernel)
theorem n00473 : Solved ⟨8,0x2218140a09060503,4,0x1000101160001011000000000⟩ :=
  smaller 0x65743210 0x6453210 5 (by decide +kernel)
theorem n00477 : Solved ⟨11,0x4130282418140a09060503,1,0x1000101140000000000000000⟩ :=
  smaller 0x987a6543210 0x5643210 7 (by decide +kernel)
theorem n00478 : Solved ⟨11,0x4230282418140a09060503,1,0x1000101100000000000000000⟩ :=
  smaller 0x987a6543210 0x5643210 7 (by decide +kernel)
theorem n00479 : Solved ⟨11,0x4430282418140a09060503,1,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00480 : Solved ⟨11,0x4830282418140a09060503,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n00481 : Solved ⟨11,0x5030282418140a09060503,1,0x1000000000000000000000000⟩ :=
  smaller 0xa0423186759 0x6103254 10 (by decide +kernel)
theorem n00482 : Solved ⟨11,0x6030282418140a09060503,1,0x0⟩ :=
  smaller 0xa9658743210 0x6453210 10 (by decide +kernel)
theorem n00476 : Solved ⟨10,0x30282418140a09060503,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨10,0x30282418140a09060503,2,0x1000101160000000000000000⟩) (includeChild 65 n00477 (includeChild 66 n00478 (includeChild 68 n00479 (includeChild 72 n00480 (includeChild 80 n00481 (includeChild 96 n00482 (noneLeft _))))))) (by decide +kernel)
theorem n00483 : Solved ⟨10,0x41282418140a09060503,2,0x1000101140000000000000000⟩ :=
  smaller 0x8796543210 0x5643210 7 (by decide +kernel)
theorem n00484 : Solved ⟨10,0x42282418140a09060503,2,0x1000101100000000000000000⟩ :=
  smaller 0x8796543210 0x5643210 7 (by decide +kernel)
theorem n00485 : Solved ⟨10,0x44282418140a09060503,2,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00486 : Solved ⟨10,0x48282418140a09060503,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n00488 : Solved ⟨11,0x6050282418140a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6050282418140a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00487 : Solved ⟨10,0x50282418140a09060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50282418140a09060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00488 (noneLeft _)) (by decide +kernel)
theorem n00489 : Solved ⟨10,0x60282418140a09060503,2,0x0⟩ :=
  smaller 0x9658743210 0x6453210 9 (by decide +kernel)
theorem n00475 : Solved ⟨9,0x282418140a09060503,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨9,0x282418140a09060503,3,0x1000101160001000000000000⟩) (includeChild 48 n00476 (includeChild 65 n00483 (includeChild 66 n00484 (includeChild 68 n00485 (includeChild 72 n00486 (includeChild 80 n00487 (includeChild 96 n00489 (noneLeft _)))))))) (by decide +kernel)
theorem n00491 : Solved ⟨10,0x41302418140a09060503,2,0x1000101140000000000000000⟩ :=
  smaller 0x8796543210 0x5643210 7 (by decide +kernel)
theorem n00492 : Solved ⟨10,0x42302418140a09060503,2,0x1000101100000000000000000⟩ :=
  smaller 0x8796543210 0x5643210 7 (by decide +kernel)
theorem n00493 : Solved ⟨10,0x44302418140a09060503,2,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00496 : Solved ⟨12,0x605048302418140a09060503,0,0x0⟩ :=
  smaller 0x423196ba758 0x1036254 5 (by decide +kernel)
theorem n00495 : Solved ⟨11,0x5048302418140a09060503,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨11,0x5048302418140a09060503,1,0x1000000000000000000000000⟩) (includeChild 96 n00496 (noneLeft _)) (by decide +kernel)
theorem n00497 : Solved ⟨11,0x6048302418140a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6048302418140a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00494 : Solved ⟨10,0x48302418140a09060503,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x48302418140a09060503,2,0x1000100000000000000000000⟩) (includeChild 80 n00495 (includeChild 96 n00497 (noneLeft _))) (by decide +kernel)
theorem n00499 : Solved ⟨11,0x6050302418140a09060503,1,0x0⟩ :=
  smaller 0x42316a9758 0x1036254 5 (by decide +kernel)
theorem n00498 : Solved ⟨10,0x50302418140a09060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50302418140a09060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00499 (noneLeft _)) (by decide +kernel)
theorem n00500 : Solved ⟨10,0x60302418140a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60302418140a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00490 : Solved ⟨9,0x302418140a09060503,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x302418140a09060503,3,0x1000101160000000000000000⟩) (includeChild 65 n00491 (includeChild 66 n00492 (includeChild 68 n00493 (includeChild 72 n00494 (includeChild 80 n00498 (includeChild 96 n00500 (noneLeft _))))))) (by decide +kernel)
theorem n00501 : Solved ⟨9,0x412418140a09060503,3,0x1000101140000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n00502 : Solved ⟨9,0x422418140a09060503,3,0x1000101100000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n00503 : Solved ⟨9,0x442418140a09060503,3,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00505 : Solved ⟨10,0x50482418140a09060503,2,0x1000000000000000000000000⟩ :=
  smaller 0x7985621430 0x5642310 8 (by decide +kernel)
theorem n00506 : Solved ⟨10,0x60482418140a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60482418140a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00504 : Solved ⟨9,0x482418140a09060503,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x482418140a09060503,3,0x1000100000000000000000000⟩) (includeChild 80 n00505 (includeChild 96 n00506 (noneLeft _))) (by decide +kernel)
theorem n00508 : Solved ⟨10,0x60502418140a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60502418140a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00507 : Solved ⟨9,0x502418140a09060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x502418140a09060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00508 (noneLeft _)) (by decide +kernel)
theorem n00509 : Solved ⟨9,0x602418140a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x602418140a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00474 : Solved ⟨8,0x2418140a09060503,4,0x1000101160001010000000000⟩ :=
  fork (s:=⟨8,0x2418140a09060503,4,0x1000101160001010000000000⟩) (includeChild 40 n00475 (includeChild 48 n00490 (includeChild 65 n00501 (includeChild 66 n00502 (includeChild 68 n00503 (includeChild 72 n00504 (includeChild 80 n00507 (includeChild 96 n00509 (noneLeft _))))))))) (by decide +kernel)
theorem n00510 : Solved ⟨8,0x2818140a09060503,4,0x1000101160001000000000000⟩ :=
  smaller 0x75621430 0x6542310 7 (by decide +kernel)
theorem n00512 : Solved ⟨9,0x413018140a09060503,3,0x1000101140000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n00513 : Solved ⟨9,0x423018140a09060503,3,0x1000101100000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n00514 : Solved ⟨9,0x443018140a09060503,3,0x1000101000000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n00515 : Solved ⟨9,0x483018140a09060503,3,0x1000100000000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n00517 : Solved ⟨10,0x60503018140a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60503018140a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00516 : Solved ⟨9,0x503018140a09060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x503018140a09060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00517 (noneLeft _)) (by decide +kernel)
theorem n00518 : Solved ⟨9,0x603018140a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x603018140a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00511 : Solved ⟨8,0x3018140a09060503,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x3018140a09060503,4,0x1000101160000000000000000⟩) (includeChild 65 n00512 (includeChild 66 n00513 (includeChild 68 n00514 (includeChild 72 n00515 (includeChild 80 n00516 (includeChild 96 n00518 (noneLeft _))))))) (by decide +kernel)
theorem n00519 : Solved ⟨8,0x4118140a09060503,4,0x1000101140000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n00520 : Solved ⟨8,0x4218140a09060503,4,0x1000101100000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n00521 : Solved ⟨8,0x4418140a09060503,4,0x1000101000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n00522 : Solved ⟨8,0x4818140a09060503,4,0x1000100000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n00523 : Solved ⟨8,0x5018140a09060503,4,0x1000000000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n00524 : Solved ⟨8,0x6018140a09060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6018140a09060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00471 : Solved ⟨7,0x18140a09060503,5,0x1000101160001011600000000⟩ :=
  fork (s:=⟨7,0x18140a09060503,5,0x1000101160001011600000000⟩) (includeChild 33 n00472 (includeChild 34 n00473 (includeChild 36 n00474 (includeChild 40 n00510 (includeChild 48 n00511 (includeChild 65 n00519 (includeChild 66 n00520 (includeChild 68 n00521 (includeChild 72 n00522 (includeChild 80 n00523 (includeChild 96 n00524 (noneLeft _)))))))))))) (by decide +kernel)
theorem n00525 : Solved ⟨7,0x21140a09060503,5,0x1000101160001011400000000⟩ :=
  smaller 0x5643210 0x6453210 5 (by decide +kernel)
theorem n00526 : Solved ⟨7,0x22140a09060503,5,0x1000101160001011000000000⟩ :=
  smaller 0x5643210 0x6453210 5 (by decide +kernel)
theorem n00528 : Solved ⟨8,0x2824140a09060503,4,0x1000101160001000000000000⟩ :=
  smaller 0x57643210 0x6453210 6 (by decide +kernel)
theorem n00530 : Solved ⟨9,0x413024140a09060503,3,0x1000101140000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n00531 : Solved ⟨9,0x423024140a09060503,3,0x1000101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n00532 : Solved ⟨9,0x443024140a09060503,3,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00535 : Solved ⟨11,0x6050483024140a09060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6050483024140a09060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00534 : Solved ⟨10,0x50483024140a09060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50483024140a09060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00535 (noneLeft _)) (by decide +kernel)
theorem n00536 : Solved ⟨10,0x60483024140a09060503,2,0x0⟩ :=
  smaller 0x9875643210 0x6453210 9 (by decide +kernel)
theorem n00533 : Solved ⟨9,0x483024140a09060503,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x483024140a09060503,3,0x1000100000000000000000000⟩) (includeChild 80 n00534 (includeChild 96 n00536 (noneLeft _))) (by decide +kernel)
theorem n00538 : Solved ⟨10,0x60503024140a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60503024140a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00537 : Solved ⟨9,0x503024140a09060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x503024140a09060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00538 (noneLeft _)) (by decide +kernel)
theorem n00539 : Solved ⟨9,0x603024140a09060503,3,0x0⟩ :=
  smaller 0x875643210 0x6453210 8 (by decide +kernel)
theorem n00529 : Solved ⟨8,0x3024140a09060503,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x3024140a09060503,4,0x1000101160000000000000000⟩) (includeChild 65 n00530 (includeChild 66 n00531 (includeChild 68 n00532 (includeChild 72 n00533 (includeChild 80 n00537 (includeChild 96 n00539 (noneLeft _))))))) (by decide +kernel)
theorem n00540 : Solved ⟨8,0x4124140a09060503,4,0x1000101140000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00541 : Solved ⟨8,0x4224140a09060503,4,0x1000101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00542 : Solved ⟨8,0x4424140a09060503,4,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n00545 : Solved ⟨10,0x60504824140a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60504824140a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00544 : Solved ⟨9,0x504824140a09060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504824140a09060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00545 (noneLeft _)) (by decide +kernel)
theorem n00546 : Solved ⟨9,0x604824140a09060503,3,0x0⟩ :=
  smaller 0x875643210 0x6453210 8 (by decide +kernel)
theorem n00543 : Solved ⟨8,0x4824140a09060503,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4824140a09060503,4,0x1000100000000000000000000⟩) (includeChild 80 n00544 (includeChild 96 n00546 (noneLeft _))) (by decide +kernel)
theorem n00548 : Solved ⟨9,0x605024140a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x605024140a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00547 : Solved ⟨8,0x5024140a09060503,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5024140a09060503,4,0x1000000000000000000000000⟩) (includeChild 96 n00548 (noneLeft _)) (by decide +kernel)
theorem n00549 : Solved ⟨8,0x6024140a09060503,4,0x0⟩ :=
  smaller 0x75643210 0x6453210 7 (by decide +kernel)
theorem n00527 : Solved ⟨7,0x24140a09060503,5,0x1000101160001010000000000⟩ :=
  fork (s:=⟨7,0x24140a09060503,5,0x1000101160001010000000000⟩) (includeChild 40 n00528 (includeChild 48 n00529 (includeChild 65 n00540 (includeChild 66 n00541 (includeChild 68 n00542 (includeChild 72 n00543 (includeChild 80 n00547 (includeChild 96 n00549 (noneLeft _))))))))) (by decide +kernel)
theorem n00552 : Solved ⟨9,0x413028140a09060503,3,0x1000101140000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n00553 : Solved ⟨9,0x423028140a09060503,3,0x1000101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n00554 : Solved ⟨9,0x443028140a09060503,3,0x1000101000000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n00555 : Solved ⟨9,0x483028140a09060503,3,0x1000100000000000000000000⟩ :=
  smaller 0x875621430 0x6452310 8 (by decide +kernel)
theorem n00557 : Solved ⟨10,0x60503028140a09060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60503028140a09060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00556 : Solved ⟨9,0x503028140a09060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x503028140a09060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00557 (noneLeft _)) (by decide +kernel)
theorem n00558 : Solved ⟨9,0x603028140a09060503,3,0x0⟩ :=
  smaller 0x875621430 0x6452310 8 (by decide +kernel)
theorem n00551 : Solved ⟨8,0x3028140a09060503,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x3028140a09060503,4,0x1000101160000000000000000⟩) (includeChild 65 n00552 (includeChild 66 n00553 (includeChild 68 n00554 (includeChild 72 n00555 (includeChild 80 n00556 (includeChild 96 n00558 (noneLeft _))))))) (by decide +kernel)
theorem n00559 : Solved ⟨8,0x4128140a09060503,4,0x1000101140000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00560 : Solved ⟨8,0x4228140a09060503,4,0x1000101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00561 : Solved ⟨8,0x4428140a09060503,4,0x1000101000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00562 : Solved ⟨8,0x4828140a09060503,4,0x1000100000000000000000000⟩ :=
  smaller 0x75621430 0x6452310 7 (by decide +kernel)
theorem n00564 : Solved ⟨9,0x605028140a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x605028140a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00563 : Solved ⟨8,0x5028140a09060503,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5028140a09060503,4,0x1000000000000000000000000⟩) (includeChild 96 n00564 (noneLeft _)) (by decide +kernel)
theorem n00565 : Solved ⟨8,0x6028140a09060503,4,0x0⟩ :=
  smaller 0x75621430 0x6452310 7 (by decide +kernel)
theorem n00550 : Solved ⟨7,0x28140a09060503,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x28140a09060503,5,0x1000101160001000000000000⟩) (includeChild 48 n00551 (includeChild 65 n00559 (includeChild 66 n00560 (includeChild 68 n00561 (includeChild 72 n00562 (includeChild 80 n00563 (includeChild 96 n00565 (noneLeft _)))))))) (by decide +kernel)
theorem n00567 : Solved ⟨8,0x4130140a09060503,4,0x1000101140000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00568 : Solved ⟨8,0x4230140a09060503,4,0x1000101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00569 : Solved ⟨8,0x4430140a09060503,4,0x1000101000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00570 : Solved ⟨8,0x4830140a09060503,4,0x1000100000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00572 : Solved ⟨9,0x605030140a09060503,3,0x0⟩ :=
  fork (s:=⟨9,0x605030140a09060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00571 : Solved ⟨8,0x5030140a09060503,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5030140a09060503,4,0x1000000000000000000000000⟩) (includeChild 96 n00572 (noneLeft _)) (by decide +kernel)
theorem n00573 : Solved ⟨8,0x6030140a09060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6030140a09060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00566 : Solved ⟨7,0x30140a09060503,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x30140a09060503,5,0x1000101160000000000000000⟩) (includeChild 65 n00567 (includeChild 66 n00568 (includeChild 68 n00569 (includeChild 72 n00570 (includeChild 80 n00571 (includeChild 96 n00573 (noneLeft _))))))) (by decide +kernel)
theorem n00574 : Solved ⟨7,0x41140a09060503,5,0x1000101140000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00575 : Solved ⟨7,0x42140a09060503,5,0x1000101100000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00576 : Solved ⟨7,0x44140a09060503,5,0x1000101000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00577 : Solved ⟨7,0x48140a09060503,5,0x1000100000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00578 : Solved ⟨7,0x50140a09060503,5,0x1000000000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00579 : Solved ⟨7,0x60140a09060503,5,0x0⟩ :=
  fork (s:=⟨7,0x60140a09060503,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00470 : Solved ⟨6,0x140a09060503,6,0x1000101160001011601000000⟩ :=
  fork (s:=⟨6,0x140a09060503,6,0x1000101160001011601000000⟩) (includeChild 24 n00471 (includeChild 33 n00525 (includeChild 34 n00526 (includeChild 36 n00527 (includeChild 40 n00550 (includeChild 48 n00566 (includeChild 65 n00574 (includeChild 66 n00575 (includeChild 68 n00576 (includeChild 72 n00577 (includeChild 80 n00578 (includeChild 96 n00579 (noneLeft _))))))))))))) (by decide +kernel)
theorem n00580 : Solved ⟨6,0x180a09060503,6,0x1000101160001011600000000⟩ :=
  smaller 0x521430 0x6542310 5 (by decide +kernel)
theorem n00581 : Solved ⟨6,0x210a09060503,6,0x1000101160001011400000000⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n00582 : Solved ⟨6,0x220a09060503,6,0x1000101160001011000000000⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n00583 : Solved ⟨6,0x240a09060503,6,0x1000101160001010000000000⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n00584 : Solved ⟨6,0x280a09060503,6,0x1000101160001000000000000⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n00586 : Solved ⟨7,0x41300a09060503,5,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n00587 : Solved ⟨7,0x42300a09060503,5,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n00588 : Solved ⟨7,0x44300a09060503,5,0x1000101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n00589 : Solved ⟨7,0x48300a09060503,5,0x1000100000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n00591 : Solved ⟨8,0x6050300a09060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6050300a09060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00590 : Solved ⟨7,0x50300a09060503,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50300a09060503,5,0x1000000000000000000000000⟩) (includeChild 96 n00591 (noneLeft _)) (by decide +kernel)
theorem n00592 : Solved ⟨7,0x60300a09060503,5,0x0⟩ :=
  smaller 0x6543210 0x6453210 6 (by decide +kernel)
theorem n00585 : Solved ⟨6,0x300a09060503,6,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x300a09060503,6,0x1000101160000000000000000⟩) (includeChild 65 n00586 (includeChild 66 n00587 (includeChild 68 n00588 (includeChild 72 n00589 (includeChild 80 n00590 (includeChild 96 n00592 (noneLeft _))))))) (by decide +kernel)
theorem n00593 : Solved ⟨6,0x410a09060503,6,0x1000101140000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00594 : Solved ⟨6,0x420a09060503,6,0x1000101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00595 : Solved ⟨6,0x440a09060503,6,0x1000101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00596 : Solved ⟨6,0x480a09060503,6,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00597 : Solved ⟨6,0x500a09060503,6,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00598 : Solved ⟨6,0x600a09060503,6,0x0⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n00599 : Solved ⟨5,0xc09060503,7,0x1000101160001011601160000⟩ :=
  smaller 0x43201 0x6543120 4 (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n00601 : Solved ⟨6,0x121109060503,6,0x1000101160001011601100000⟩ :=
  smaller 0x354210 0x6534210 4 (by decide +kernel)
theorem n00602 : Solved ⟨6,0x141109060503,6,0x1000101160001011601000000⟩ :=
  smaller 0x354210 0x6534210 4 (by decide +kernel)
theorem n00604 : Solved ⟨7,0x21181109060503,5,0x1000101160001011400000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00606 : Solved ⟨8,0x2422181109060503,4,0x1000101160001010000000000⟩ :=
  smaller 0x54376120 0x6435201 4 (by decide +kernel)
theorem n00608 : Solved ⟨9,0x302822181109060503,3,0x1000101160000000000000000⟩ :=
  smaller 0x687210543 0x6521430 7 (by decide +kernel)
theorem n00609 : Solved ⟨9,0x412822181109060503,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00611 : Solved ⟨10,0x44422822181109060503,2,0x1000101000000000000000000⟩ :=
  smaller 0x7698543210 0x5643210 7 (by decide +kernel)
theorem n00613 : Solved ⟨11,0x5048422822181109060503,1,0x1000000000000000000000000⟩ :=
  smaller 0x76a98543210 0x5643210 8 (by decide +kernel)
theorem n00614 : Solved ⟨11,0x6048422822181109060503,1,0x0⟩ :=
  smaller 0x54973a86120 0x4365201 8 (by decide +kernel)
theorem n00612 : Solved ⟨10,0x48422822181109060503,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x48422822181109060503,2,0x1000100000000000000000000⟩) (includeChild 80 n00613 (includeChild 96 n00614 (noneLeft _))) (by decide +kernel)
theorem n00616 : Solved ⟨11,0x6050422822181109060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6050422822181109060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00615 : Solved ⟨10,0x50422822181109060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50422822181109060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00616 (noneLeft _)) (by decide +kernel)
theorem n00617 : Solved ⟨10,0x60422822181109060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60422822181109060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00610 : Solved ⟨9,0x422822181109060503,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x422822181109060503,3,0x1000101100000000000000000⟩) (includeChild 68 n00611 (includeChild 72 n00612 (includeChild 80 n00615 (includeChild 96 n00617 (noneLeft _))))) (by decide +kernel)
theorem n00619 : Solved ⟨10,0x48442822181109060503,2,0x1000100000000000000000000⟩ :=
  smaller 0x8967210543 0x6521430 8 (by decide +kernel)
theorem n00621 : Solved ⟨11,0x6050442822181109060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6050442822181109060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00620 : Solved ⟨10,0x50442822181109060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50442822181109060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00621 (noneLeft _)) (by decide +kernel)
theorem n00622 : Solved ⟨10,0x60442822181109060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60442822181109060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00618 : Solved ⟨9,0x442822181109060503,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x442822181109060503,3,0x1000101000000000000000000⟩) (includeChild 72 n00619 (includeChild 80 n00620 (includeChild 96 n00622 (noneLeft _)))) (by decide +kernel)
theorem n00623 : Solved ⟨9,0x482822181109060503,3,0x1000100000000000000000000⟩ :=
  smaller 0x867210543 0x6521430 8 (by decide +kernel)
theorem n00624 : Solved ⟨9,0x502822181109060503,3,0x1000000000000000000000000⟩ :=
  smaller 0x867210543 0x6521430 8 (by decide +kernel)
theorem n00625 : Solved ⟨9,0x602822181109060503,3,0x0⟩ :=
  fork (s:=⟨9,0x602822181109060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00607 : Solved ⟨8,0x2822181109060503,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨8,0x2822181109060503,4,0x1000101160001000000000000⟩) (includeChild 48 n00608 (includeChild 65 n00609 (includeChild 66 n00610 (includeChild 68 n00618 (includeChild 72 n00623 (includeChild 80 n00624 (includeChild 96 n00625 (noneLeft _)))))))) (by decide +kernel)
theorem n00626 : Solved ⟨8,0x3022181109060503,4,0x1000101160000000000000000⟩ :=
  smaller 0x76534210 0x6534210 7 (by decide +kernel)
theorem n00627 : Solved ⟨8,0x4122181109060503,4,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00629 : Solved ⟨9,0x444222181109060503,3,0x1000101000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n00630 : Solved ⟨9,0x484222181109060503,3,0x1000100000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n00631 : Solved ⟨9,0x504222181109060503,3,0x1000000000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n00632 : Solved ⟨9,0x604222181109060503,3,0x0⟩ :=
  fork (s:=⟨9,0x604222181109060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00628 : Solved ⟨8,0x4222181109060503,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x4222181109060503,4,0x1000101100000000000000000⟩) (includeChild 68 n00629 (includeChild 72 n00630 (includeChild 80 n00631 (includeChild 96 n00632 (noneLeft _))))) (by decide +kernel)
theorem n00634 : Solved ⟨9,0x484422181109060503,3,0x1000100000000000000000000⟩ :=
  smaller 0x687543201 0x5643120 7 (by decide +kernel)
theorem n00635 : Solved ⟨9,0x504422181109060503,3,0x1000000000000000000000000⟩ :=
  smaller 0x876534210 0x6534210 8 (by decide +kernel)
theorem n00636 : Solved ⟨9,0x604422181109060503,3,0x0⟩ :=
  fork (s:=⟨9,0x604422181109060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00633 : Solved ⟨8,0x4422181109060503,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x4422181109060503,4,0x1000101000000000000000000⟩) (includeChild 72 n00634 (includeChild 80 n00635 (includeChild 96 n00636 (noneLeft _)))) (by decide +kernel)
theorem n00638 : Solved ⟨9,0x504822181109060503,3,0x1000000000000000000000000⟩ :=
  smaller 0x687210543 0x5621430 7 (by decide +kernel)
theorem n00639 : Solved ⟨9,0x604822181109060503,3,0x0⟩ :=
  fork (s:=⟨9,0x604822181109060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00637 : Solved ⟨8,0x4822181109060503,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4822181109060503,4,0x1000100000000000000000000⟩) (includeChild 80 n00638 (includeChild 96 n00639 (noneLeft _))) (by decide +kernel)
theorem n00640 : Solved ⟨8,0x5022181109060503,4,0x1000000000000000000000000⟩ :=
  smaller 0x76534210 0x6534210 7 (by decide +kernel)
theorem n00641 : Solved ⟨8,0x6022181109060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6022181109060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00605 : Solved ⟨7,0x22181109060503,5,0x1000101160001011000000000⟩ :=
  fork (s:=⟨7,0x22181109060503,5,0x1000101160001011000000000⟩) (includeChild 36 n00606 (includeChild 40 n00607 (includeChild 48 n00626 (includeChild 65 n00627 (includeChild 66 n00628 (includeChild 68 n00633 (includeChild 72 n00637 (includeChild 80 n00640 (includeChild 96 n00641 (noneLeft _)))))))))) (by decide +kernel)
theorem n00642 : Solved ⟨7,0x24181109060503,5,0x1000101160001010000000000⟩ :=
  smaller 0x6543201 0x6543120 6 (by decide +kernel)
theorem n00643 : Solved ⟨7,0x28181109060503,5,0x1000101160001000000000000⟩ :=
  smaller 0x6210543 0x6521430 6 (by decide +kernel)
theorem n00644 : Solved ⟨7,0x30181109060503,5,0x1000101160000000000000000⟩ :=
  smaller 0x6534210 0x6534210 6 (by decide +kernel)
theorem n00645 : Solved ⟨7,0x41181109060503,5,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00646 : Solved ⟨7,0x42181109060503,5,0x1000101100000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00647 : Solved ⟨7,0x44181109060503,5,0x1000101000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00648 : Solved ⟨7,0x48181109060503,5,0x1000100000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00649 : Solved ⟨7,0x50181109060503,5,0x1000000000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00650 : Solved ⟨7,0x60181109060503,5,0x0⟩ :=
  fork (s:=⟨7,0x60181109060503,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00603 : Solved ⟨6,0x181109060503,6,0x1000101160001011600000000⟩ :=
  fork (s:=⟨6,0x181109060503,6,0x1000101160001011600000000⟩) (includeChild 33 n00604 (includeChild 34 n00605 (includeChild 36 n00642 (includeChild 40 n00643 (includeChild 48 n00644 (includeChild 65 n00645 (includeChild 66 n00646 (includeChild 68 n00647 (includeChild 72 n00648 (includeChild 80 n00649 (includeChild 96 n00650 (noneLeft _)))))))))))) (by decide +kernel)
theorem n00651 : Solved ⟨6,0x211109060503,6,0x1000101160001011400000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00653 : Solved ⟨7,0x24221109060503,5,0x1000101160001010000000000⟩ :=
  smaller 0x4365120 0x6435201 4 (by decide +kernel)
theorem n00656 : Solved ⟨9,0x413028221109060503,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00658 : Solved ⟨10,0x44423028221109060503,2,0x1000101000000000000000000⟩ :=
  smaller 0x7659843210 0x5643210 6 (by decide +kernel)
theorem n00661 : Solved ⟨12,0x605048423028221109060503,0,0x0⟩ :=
  smaller 0xa74963b85120 0x4365201 5 (by decide +kernel)
theorem n00660 : Solved ⟨11,0x5048423028221109060503,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨11,0x5048423028221109060503,1,0x1000000000000000000000000⟩) (includeChild 96 n00661 (noneLeft _)) (by decide +kernel)
theorem n00662 : Solved ⟨11,0x6048423028221109060503,1,0x0⟩ :=
  smaller 0x74963a85120 0x4365201 5 (by decide +kernel)
theorem n00659 : Solved ⟨10,0x48423028221109060503,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x48423028221109060503,2,0x1000100000000000000000000⟩) (includeChild 80 n00660 (includeChild 96 n00662 (noneLeft _))) (by decide +kernel)
theorem n00663 : Solved ⟨10,0x50423028221109060503,2,0x1000000000000000000000000⟩ :=
  smaller 0x9867534210 0x6534210 9 (by decide +kernel)
theorem n00664 : Solved ⟨10,0x60423028221109060503,2,0x0⟩ :=
  smaller 0x7463985120 0x4365201 5 (by decide +kernel)
theorem n00657 : Solved ⟨9,0x423028221109060503,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x423028221109060503,3,0x1000101100000000000000000⟩) (includeChild 68 n00658 (includeChild 72 n00659 (includeChild 80 n00663 (includeChild 96 n00664 (noneLeft _))))) (by decide +kernel)
theorem n00668 : Solved ⟨12,0x605048443028221109060503,0,0x0⟩ :=
  smaller 0x218053496ab7 0x2103645 4 (by decide +kernel)
theorem n00667 : Solved ⟨11,0x5048443028221109060503,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨11,0x5048443028221109060503,1,0x1000000000000000000000000⟩) (includeChild 96 n00668 (noneLeft _)) (by decide +kernel)
theorem n00669 : Solved ⟨11,0x6048443028221109060503,1,0x0⟩ :=
  fork (s:=⟨11,0x6048443028221109060503,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00666 : Solved ⟨10,0x48443028221109060503,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x48443028221109060503,2,0x1000100000000000000000000⟩) (includeChild 80 n00667 (includeChild 96 n00669 (noneLeft _))) (by decide +kernel)
theorem n00670 : Solved ⟨10,0x50443028221109060503,2,0x1000000000000000000000000⟩ :=
  smaller 0x9867534210 0x6534210 9 (by decide +kernel)
theorem n00671 : Solved ⟨10,0x60443028221109060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60443028221109060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00665 : Solved ⟨9,0x443028221109060503,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x443028221109060503,3,0x1000101000000000000000000⟩) (includeChild 72 n00666 (includeChild 80 n00670 (includeChild 96 n00671 (noneLeft _)))) (by decide +kernel)
theorem n00674 : Solved ⟨11,0x6050483028221109060503,1,0x0⟩ :=
  smaller 0x210534869a7 0x2103645 4 (by decide +kernel)
theorem n00673 : Solved ⟨10,0x50483028221109060503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50483028221109060503,2,0x1000000000000000000000000⟩) (includeChild 96 n00674 (noneLeft _)) (by decide +kernel)
theorem n00675 : Solved ⟨10,0x60483028221109060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60483028221109060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00672 : Solved ⟨9,0x483028221109060503,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x483028221109060503,3,0x1000100000000000000000000⟩) (includeChild 80 n00673 (includeChild 96 n00675 (noneLeft _))) (by decide +kernel)
theorem n00676 : Solved ⟨9,0x503028221109060503,3,0x1000000000000000000000000⟩ :=
  smaller 0x867534210 0x6534210 8 (by decide +kernel)
theorem n00677 : Solved ⟨9,0x603028221109060503,3,0x0⟩ :=
  fork (s:=⟨9,0x603028221109060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00655 : Solved ⟨8,0x3028221109060503,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x3028221109060503,4,0x1000101160000000000000000⟩) (includeChild 65 n00656 (includeChild 66 n00657 (includeChild 68 n00665 (includeChild 72 n00672 (includeChild 80 n00676 (includeChild 96 n00677 (noneLeft _))))))) (by decide +kernel)
theorem n00678 : Solved ⟨8,0x4128221109060503,4,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00680 : Solved ⟨9,0x444228221109060503,3,0x1000101000000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n00681 : Solved ⟨9,0x484228221109060503,3,0x1000100000000000000000000⟩ :=
  smaller 0x486375120 0x4365201 7 (by decide +kernel)
theorem n00683 : Solved ⟨10,0x60504228221109060503,2,0x0⟩ :=
  smaller 0x8463975120 0x4365201 5 (by decide +kernel)
theorem n00682 : Solved ⟨9,0x504228221109060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504228221109060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00683 (noneLeft _)) (by decide +kernel)
theorem n00684 : Solved ⟨9,0x604228221109060503,3,0x0⟩ :=
  smaller 0x463875120 0x4365201 5 (by decide +kernel)
theorem n00679 : Solved ⟨8,0x4228221109060503,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x4228221109060503,4,0x1000101100000000000000000⟩) (includeChild 68 n00680 (includeChild 72 n00681 (includeChild 80 n00682 (includeChild 96 n00684 (noneLeft _))))) (by decide +kernel)
theorem n00687 : Solved ⟨10,0x50484428221109060503,2,0x1000000000000000000000000⟩ :=
  smaller 0x6598743201 0x5643120 7 (by decide +kernel)
theorem n00688 : Solved ⟨10,0x60484428221109060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60484428221109060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00686 : Solved ⟨9,0x484428221109060503,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x484428221109060503,3,0x1000100000000000000000000⟩) (includeChild 80 n00687 (includeChild 96 n00688 (noneLeft _))) (by decide +kernel)
theorem n00690 : Solved ⟨10,0x60504428221109060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60504428221109060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00689 : Solved ⟨9,0x504428221109060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504428221109060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00690 (noneLeft _)) (by decide +kernel)
theorem n00691 : Solved ⟨9,0x604428221109060503,3,0x0⟩ :=
  fork (s:=⟨9,0x604428221109060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00685 : Solved ⟨8,0x4428221109060503,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x4428221109060503,4,0x1000101000000000000000000⟩) (includeChild 72 n00686 (includeChild 80 n00689 (includeChild 96 n00691 (noneLeft _)))) (by decide +kernel)
theorem n00694 : Solved ⟨10,0x60504828221109060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60504828221109060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00693 : Solved ⟨9,0x504828221109060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504828221109060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00694 (noneLeft _)) (by decide +kernel)
theorem n00695 : Solved ⟨9,0x604828221109060503,3,0x0⟩ :=
  fork (s:=⟨9,0x604828221109060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00692 : Solved ⟨8,0x4828221109060503,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4828221109060503,4,0x1000100000000000000000000⟩) (includeChild 80 n00693 (includeChild 96 n00695 (noneLeft _))) (by decide +kernel)
theorem n00697 : Solved ⟨9,0x605028221109060503,3,0x0⟩ :=
  fork (s:=⟨9,0x605028221109060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00696 : Solved ⟨8,0x5028221109060503,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5028221109060503,4,0x1000000000000000000000000⟩) (includeChild 96 n00697 (noneLeft _)) (by decide +kernel)
theorem n00698 : Solved ⟨8,0x6028221109060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6028221109060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00654 : Solved ⟨7,0x28221109060503,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x28221109060503,5,0x1000101160001000000000000⟩) (includeChild 48 n00655 (includeChild 65 n00678 (includeChild 66 n00679 (includeChild 68 n00685 (includeChild 72 n00692 (includeChild 80 n00696 (includeChild 96 n00698 (noneLeft _)))))))) (by decide +kernel)
theorem n00699 : Solved ⟨7,0x30221109060503,5,0x1000101160000000000000000⟩ :=
  smaller 0x6534210 0x6534210 6 (by decide +kernel)
theorem n00700 : Solved ⟨7,0x41221109060503,5,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00702 : Solved ⟨8,0x4442221109060503,4,0x1000101000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n00703 : Solved ⟨8,0x4842221109060503,4,0x1000100000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n00704 : Solved ⟨8,0x5042221109060503,4,0x1000000000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n00705 : Solved ⟨8,0x6042221109060503,4,0x0⟩ :=
  smaller 0x43765120 0x4365201 5 (by decide +kernel)
theorem n00701 : Solved ⟨7,0x42221109060503,5,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x42221109060503,5,0x1000101100000000000000000⟩) (includeChild 68 n00702 (includeChild 72 n00703 (includeChild 80 n00704 (includeChild 96 n00705 (noneLeft _))))) (by decide +kernel)
theorem n00707 : Solved ⟨8,0x4844221109060503,4,0x1000100000000000000000000⟩ :=
  smaller 0x57643201 0x5643120 6 (by decide +kernel)
theorem n00708 : Solved ⟨8,0x5044221109060503,4,0x1000000000000000000000000⟩ :=
  smaller 0x76534210 0x6534210 7 (by decide +kernel)
theorem n00709 : Solved ⟨8,0x6044221109060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6044221109060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00706 : Solved ⟨7,0x44221109060503,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x44221109060503,5,0x1000101000000000000000000⟩) (includeChild 72 n00707 (includeChild 80 n00708 (includeChild 96 n00709 (noneLeft _)))) (by decide +kernel)
theorem n00712 : Solved ⟨9,0x605048221109060503,3,0x0⟩ :=
  fork (s:=⟨9,0x605048221109060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00711 : Solved ⟨8,0x5048221109060503,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5048221109060503,4,0x1000000000000000000000000⟩) (includeChild 96 n00712 (noneLeft _)) (by decide +kernel)
theorem n00713 : Solved ⟨8,0x6048221109060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6048221109060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00710 : Solved ⟨7,0x48221109060503,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48221109060503,5,0x1000100000000000000000000⟩) (includeChild 80 n00711 (includeChild 96 n00713 (noneLeft _))) (by decide +kernel)
theorem n00714 : Solved ⟨7,0x50221109060503,5,0x1000000000000000000000000⟩ :=
  smaller 0x6534210 0x6534210 6 (by decide +kernel)
theorem n00715 : Solved ⟨7,0x60221109060503,5,0x0⟩ :=
  fork (s:=⟨7,0x60221109060503,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00652 : Solved ⟨6,0x221109060503,6,0x1000101160001011000000000⟩ :=
  fork (s:=⟨6,0x221109060503,6,0x1000101160001011000000000⟩) (includeChild 36 n00653 (includeChild 40 n00654 (includeChild 48 n00699 (includeChild 65 n00700 (includeChild 66 n00701 (includeChild 68 n00706 (includeChild 72 n00710 (includeChild 80 n00714 (includeChild 96 n00715 (noneLeft _)))))))))) (by decide +kernel)
theorem n00716 : Solved ⟨6,0x241109060503,6,0x1000101160001010000000000⟩ :=
  smaller 0x543201 0x6543120 5 (by decide +kernel)
theorem n00719 : Solved ⟨8,0x4130281109060503,4,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00720 : Solved ⟨8,0x4230281109060503,4,0x1000101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n00721 : Solved ⟨8,0x4430281109060503,4,0x1000101000000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n00724 : Solved ⟨10,0x60504830281109060503,2,0x0⟩ :=
  smaller 0x2103475896 0x2103645 4 (by decide +kernel)
theorem n00723 : Solved ⟨9,0x504830281109060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504830281109060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00724 (noneLeft _)) (by decide +kernel)
theorem n00725 : Solved ⟨9,0x604830281109060503,3,0x0⟩ :=
  fork (s:=⟨9,0x604830281109060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00722 : Solved ⟨8,0x4830281109060503,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4830281109060503,4,0x1000100000000000000000000⟩) (includeChild 80 n00723 (includeChild 96 n00725 (noneLeft _))) (by decide +kernel)
theorem n00726 : Solved ⟨8,0x5030281109060503,4,0x1000000000000000000000000⟩ :=
  smaller 0x75634210 0x6534210 7 (by decide +kernel)
theorem n00727 : Solved ⟨8,0x6030281109060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6030281109060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00718 : Solved ⟨7,0x30281109060503,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x30281109060503,5,0x1000101160000000000000000⟩) (includeChild 65 n00719 (includeChild 66 n00720 (includeChild 68 n00721 (includeChild 72 n00722 (includeChild 80 n00726 (includeChild 96 n00727 (noneLeft _))))))) (by decide +kernel)
theorem n00728 : Solved ⟨7,0x41281109060503,5,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00729 : Solved ⟨7,0x42281109060503,5,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n00730 : Solved ⟨7,0x44281109060503,5,0x1000101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n00732 : Solved ⟨8,0x5048281109060503,4,0x1000000000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n00733 : Solved ⟨8,0x6048281109060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6048281109060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00731 : Solved ⟨7,0x48281109060503,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48281109060503,5,0x1000100000000000000000000⟩) (includeChild 80 n00732 (includeChild 96 n00733 (noneLeft _))) (by decide +kernel)
theorem n00735 : Solved ⟨8,0x6050281109060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6050281109060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00734 : Solved ⟨7,0x50281109060503,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50281109060503,5,0x1000000000000000000000000⟩) (includeChild 96 n00735 (noneLeft _)) (by decide +kernel)
theorem n00736 : Solved ⟨7,0x60281109060503,5,0x0⟩ :=
  fork (s:=⟨7,0x60281109060503,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00717 : Solved ⟨6,0x281109060503,6,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x281109060503,6,0x1000101160001000000000000⟩) (includeChild 48 n00718 (includeChild 65 n00728 (includeChild 66 n00729 (includeChild 68 n00730 (includeChild 72 n00731 (includeChild 80 n00734 (includeChild 96 n00736 (noneLeft _)))))))) (by decide +kernel)
theorem n00737 : Solved ⟨6,0x301109060503,6,0x1000101160000000000000000⟩ :=
  smaller 0x534210 0x6534210 5 (by decide +kernel)
theorem n00738 : Solved ⟨6,0x411109060503,6,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00739 : Solved ⟨6,0x421109060503,6,0x1000101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00740 : Solved ⟨6,0x441109060503,6,0x1000101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00741 : Solved ⟨6,0x481109060503,6,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00742 : Solved ⟨6,0x501109060503,6,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00743 : Solved ⟨6,0x601109060503,6,0x0⟩ :=
  fork (s:=⟨6,0x601109060503,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00600 : Solved ⟨5,0x1109060503,7,0x1000101160001011601140000⟩ :=
  fork (s:=⟨5,0x1109060503,7,0x1000101160001011601140000⟩) (includeChild 18 n00601 (includeChild 20 n00602 (includeChild 24 n00603 (includeChild 33 n00651 (includeChild 34 n00652 (includeChild 36 n00716 (includeChild 40 n00717 (includeChild 48 n00737 (includeChild 65 n00738 (includeChild 66 n00739 (includeChild 68 n00740 (includeChild 72 n00741 (includeChild 80 n00742 (includeChild 96 n00743 (noneLeft _))))))))))))))) (by decide +kernel)
theorem n00745 : Solved ⟨6,0x141209060503,6,0x1000101160001011601000000⟩ :=
  smaller 0x354120 0x6534201 4 (by decide +kernel)
theorem n00747 : Solved ⟨7,0x21181209060503,5,0x1000101160001011400000000⟩ :=
  smaller 0x5463210 0x6453210 4 (by decide +kernel)
theorem n00748 : Solved ⟨7,0x22181209060503,5,0x1000101160001011000000000⟩ :=
  smaller 0x6534120 0x6534201 6 (by decide +kernel)
theorem n00752 : Solved ⟨10,0x41302824181209060503,2,0x1000101140000000000000000⟩ :=
  smaller 0x8769543210 0x5643210 6 (by decide +kernel)
theorem n00753 : Solved ⟨10,0x42302824181209060503,2,0x1000101100000000000000000⟩ :=
  smaller 0x8769543210 0x5643210 6 (by decide +kernel)
theorem n00754 : Solved ⟨10,0x44302824181209060503,2,0x1000101000000000000000000⟩ :=
  smaller 0x9854763201 0x6453120 9 (by decide +kernel)
theorem n00755 : Solved ⟨10,0x48302824181209060503,2,0x1000100000000000000000000⟩ :=
  smaller 0x9216043875 0x6210543 9 (by decide +kernel)
theorem n00756 : Solved ⟨10,0x50302824181209060503,2,0x1000000000000000000000000⟩ :=
  smaller 0x9786534120 0x6534201 9 (by decide +kernel)
theorem n00757 : Solved ⟨10,0x60302824181209060503,2,0x0⟩ :=
  smaller 0x9854763201 0x6453120 9 (by decide +kernel)
theorem n00751 : Solved ⟨9,0x302824181209060503,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x302824181209060503,3,0x1000101160000000000000000⟩) (includeChild 65 n00752 (includeChild 66 n00753 (includeChild 68 n00754 (includeChild 72 n00755 (includeChild 80 n00756 (includeChild 96 n00757 (noneLeft _))))))) (by decide +kernel)
theorem n00758 : Solved ⟨9,0x412824181209060503,3,0x1000101140000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n00759 : Solved ⟨9,0x422824181209060503,3,0x1000101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n00760 : Solved ⟨9,0x442824181209060503,3,0x1000101000000000000000000⟩ :=
  smaller 0x854763201 0x6453120 8 (by decide +kernel)
theorem n00762 : Solved ⟨10,0x50482824181209060503,2,0x1000000000000000000000000⟩ :=
  smaller 0x6217043985 0x2510643 6 (by decide +kernel)
theorem n00763 : Solved ⟨10,0x60482824181209060503,2,0x0⟩ :=
  smaller 0x9854763201 0x6453120 9 (by decide +kernel)
theorem n00761 : Solved ⟨9,0x482824181209060503,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x482824181209060503,3,0x1000100000000000000000000⟩) (includeChild 80 n00762 (includeChild 96 n00763 (noneLeft _))) (by decide +kernel)
theorem n00765 : Solved ⟨10,0x60502824181209060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60502824181209060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00764 : Solved ⟨9,0x502824181209060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x502824181209060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00765 (noneLeft _)) (by decide +kernel)
theorem n00766 : Solved ⟨9,0x602824181209060503,3,0x0⟩ :=
  smaller 0x854763201 0x6453120 8 (by decide +kernel)
theorem n00750 : Solved ⟨8,0x2824181209060503,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨8,0x2824181209060503,4,0x1000101160001000000000000⟩) (includeChild 48 n00751 (includeChild 65 n00758 (includeChild 66 n00759 (includeChild 68 n00760 (includeChild 72 n00761 (includeChild 80 n00764 (includeChild 96 n00766 (noneLeft _)))))))) (by decide +kernel)
theorem n00767 : Solved ⟨8,0x3024181209060503,4,0x1000101160000000000000000⟩ :=
  smaller 0x76534120 0x6534201 7 (by decide +kernel)
theorem n00768 : Solved ⟨8,0x4124181209060503,4,0x1000101140000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00769 : Solved ⟨8,0x4224181209060503,4,0x1000101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00770 : Solved ⟨8,0x4424181209060503,4,0x1000101000000000000000000⟩ :=
  smaller 0x54376021 0x4365102 4 (by decide +kernel)
theorem n00773 : Solved ⟨10,0x60504824181209060503,2,0x0⟩ :=
  fork (s:=⟨10,0x60504824181209060503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00772 : Solved ⟨9,0x504824181209060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504824181209060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00773 (noneLeft _)) (by decide +kernel)
theorem n00774 : Solved ⟨9,0x604824181209060503,3,0x0⟩ :=
  fork (s:=⟨9,0x604824181209060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00771 : Solved ⟨8,0x4824181209060503,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4824181209060503,4,0x1000100000000000000000000⟩) (includeChild 80 n00772 (includeChild 96 n00774 (noneLeft _))) (by decide +kernel)
theorem n00775 : Solved ⟨8,0x5024181209060503,4,0x1000000000000000000000000⟩ :=
  smaller 0x76534120 0x6534201 7 (by decide +kernel)
theorem n00776 : Solved ⟨8,0x6024181209060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6024181209060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00749 : Solved ⟨7,0x24181209060503,5,0x1000101160001010000000000⟩ :=
  fork (s:=⟨7,0x24181209060503,5,0x1000101160001010000000000⟩) (includeChild 40 n00750 (includeChild 48 n00767 (includeChild 65 n00768 (includeChild 66 n00769 (includeChild 68 n00770 (includeChild 72 n00771 (includeChild 80 n00775 (includeChild 96 n00776 (noneLeft _))))))))) (by decide +kernel)
theorem n00779 : Solved ⟨9,0x413028181209060503,3,0x1000101140000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n00780 : Solved ⟨9,0x423028181209060503,3,0x1000101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n00781 : Solved ⟨9,0x443028181209060503,3,0x1000101000000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n00782 : Solved ⟨9,0x483028181209060503,3,0x1000100000000000000000000⟩ :=
  smaller 0x821043765 0x6210543 8 (by decide +kernel)
theorem n00783 : Solved ⟨9,0x503028181209060503,3,0x1000000000000000000000000⟩ :=
  smaller 0x867534120 0x6534201 8 (by decide +kernel)
theorem n00784 : Solved ⟨9,0x603028181209060503,3,0x0⟩ :=
  smaller 0x821043765 0x6210543 8 (by decide +kernel)
theorem n00778 : Solved ⟨8,0x3028181209060503,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x3028181209060503,4,0x1000101160000000000000000⟩) (includeChild 65 n00779 (includeChild 66 n00780 (includeChild 68 n00781 (includeChild 72 n00782 (includeChild 80 n00783 (includeChild 96 n00784 (noneLeft _))))))) (by decide +kernel)
theorem n00785 : Solved ⟨8,0x4128181209060503,4,0x1000101140000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00786 : Solved ⟨8,0x4228181209060503,4,0x1000101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00787 : Solved ⟨8,0x4428181209060503,4,0x1000101000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n00789 : Solved ⟨9,0x504828181209060503,3,0x1000000000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n00790 : Solved ⟨9,0x604828181209060503,3,0x0⟩ :=
  smaller 0x214053876 0x2140653 4 (by decide +kernel)
theorem n00788 : Solved ⟨8,0x4828181209060503,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4828181209060503,4,0x1000100000000000000000000⟩) (includeChild 80 n00789 (includeChild 96 n00790 (noneLeft _))) (by decide +kernel)
theorem n00792 : Solved ⟨9,0x605028181209060503,3,0x0⟩ :=
  fork (s:=⟨9,0x605028181209060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00791 : Solved ⟨8,0x5028181209060503,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5028181209060503,4,0x1000000000000000000000000⟩) (includeChild 96 n00792 (noneLeft _)) (by decide +kernel)
theorem n00793 : Solved ⟨8,0x6028181209060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6028181209060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00777 : Solved ⟨7,0x28181209060503,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x28181209060503,5,0x1000101160001000000000000⟩) (includeChild 48 n00778 (includeChild 65 n00785 (includeChild 66 n00786 (includeChild 68 n00787 (includeChild 72 n00788 (includeChild 80 n00791 (includeChild 96 n00793 (noneLeft _)))))))) (by decide +kernel)
theorem n00794 : Solved ⟨7,0x30181209060503,5,0x1000101160000000000000000⟩ :=
  smaller 0x6534120 0x6534201 6 (by decide +kernel)
theorem n00795 : Solved ⟨7,0x41181209060503,5,0x1000101140000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00796 : Solved ⟨7,0x42181209060503,5,0x1000101100000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00797 : Solved ⟨7,0x44181209060503,5,0x1000101000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00798 : Solved ⟨7,0x48181209060503,5,0x1000100000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00799 : Solved ⟨7,0x50181209060503,5,0x1000000000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n00800 : Solved ⟨7,0x60181209060503,5,0x0⟩ :=
  fork (s:=⟨7,0x60181209060503,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00746 : Solved ⟨6,0x181209060503,6,0x1000101160001011600000000⟩ :=
  fork (s:=⟨6,0x181209060503,6,0x1000101160001011600000000⟩) (includeChild 33 n00747 (includeChild 34 n00748 (includeChild 36 n00749 (includeChild 40 n00777 (includeChild 48 n00794 (includeChild 65 n00795 (includeChild 66 n00796 (includeChild 68 n00797 (includeChild 72 n00798 (includeChild 80 n00799 (includeChild 96 n00800 (noneLeft _)))))))))))) (by decide +kernel)
theorem n00801 : Solved ⟨6,0x211209060503,6,0x1000101160001011400000000⟩ :=
  smaller 0x453210 0x6453210 4 (by decide +kernel)
theorem n00802 : Solved ⟨6,0x221209060503,6,0x1000101160001011000000000⟩ :=
  smaller 0x534120 0x6534201 5 (by decide +kernel)
theorem n00804 : Solved ⟨7,0x28241209060503,5,0x1000101160001000000000000⟩ :=
  smaller 0x4653201 0x6453120 5 (by decide +kernel)
theorem n00805 : Solved ⟨7,0x30241209060503,5,0x1000101160000000000000000⟩ :=
  smaller 0x6534120 0x6534201 6 (by decide +kernel)
theorem n00806 : Solved ⟨7,0x41241209060503,5,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n00807 : Solved ⟨7,0x42241209060503,5,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n00808 : Solved ⟨7,0x44241209060503,5,0x1000101000000000000000000⟩ :=
  smaller 0x6453201 0x6453120 6 (by decide +kernel)
theorem n00811 : Solved ⟨9,0x605048241209060503,3,0x0⟩ :=
  fork (s:=⟨9,0x605048241209060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00810 : Solved ⟨8,0x5048241209060503,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5048241209060503,4,0x1000000000000000000000000⟩) (includeChild 96 n00811 (noneLeft _)) (by decide +kernel)
theorem n00812 : Solved ⟨8,0x6048241209060503,4,0x0⟩ :=
  smaller 0x76453201 0x6453120 7 (by decide +kernel)
theorem n00809 : Solved ⟨7,0x48241209060503,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48241209060503,5,0x1000100000000000000000000⟩) (includeChild 80 n00810 (includeChild 96 n00812 (noneLeft _))) (by decide +kernel)
theorem n00813 : Solved ⟨7,0x50241209060503,5,0x1000000000000000000000000⟩ :=
  smaller 0x6534120 0x6534201 6 (by decide +kernel)
theorem n00814 : Solved ⟨7,0x60241209060503,5,0x0⟩ :=
  smaller 0x6453201 0x6453120 6 (by decide +kernel)
theorem n00803 : Solved ⟨6,0x241209060503,6,0x1000101160001010000000000⟩ :=
  fork (s:=⟨6,0x241209060503,6,0x1000101160001010000000000⟩) (includeChild 40 n00804 (includeChild 48 n00805 (includeChild 65 n00806 (includeChild 66 n00807 (includeChild 68 n00808 (includeChild 72 n00809 (includeChild 80 n00813 (includeChild 96 n00814 (noneLeft _))))))))) (by decide +kernel)
theorem n00817 : Solved ⟨8,0x4130281209060503,4,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n00818 : Solved ⟨8,0x4230281209060503,4,0x1000101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n00819 : Solved ⟨8,0x4430281209060503,4,0x1000101000000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n00822 : Solved ⟨10,0x60504830281209060503,2,0x0⟩ :=
  smaller 0x2140863975 0x2140653 5 (by decide +kernel)
theorem n00821 : Solved ⟨9,0x504830281209060503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504830281209060503,3,0x1000000000000000000000000⟩) (includeChild 96 n00822 (noneLeft _)) (by decide +kernel)
theorem n00823 : Solved ⟨9,0x604830281209060503,3,0x0⟩ :=
  fork (s:=⟨9,0x604830281209060503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00820 : Solved ⟨8,0x4830281209060503,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4830281209060503,4,0x1000100000000000000000000⟩) (includeChild 80 n00821 (includeChild 96 n00823 (noneLeft _))) (by decide +kernel)
theorem n00824 : Solved ⟨8,0x5030281209060503,4,0x1000000000000000000000000⟩ :=
  smaller 0x75634120 0x6534201 7 (by decide +kernel)
theorem n00825 : Solved ⟨8,0x6030281209060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6030281209060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00816 : Solved ⟨7,0x30281209060503,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x30281209060503,5,0x1000101160000000000000000⟩) (includeChild 65 n00817 (includeChild 66 n00818 (includeChild 68 n00819 (includeChild 72 n00820 (includeChild 80 n00824 (includeChild 96 n00825 (noneLeft _))))))) (by decide +kernel)
theorem n00826 : Solved ⟨7,0x41281209060503,5,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n00827 : Solved ⟨7,0x42281209060503,5,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n00828 : Solved ⟨7,0x44281209060503,5,0x1000101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n00830 : Solved ⟨8,0x5048281209060503,4,0x1000000000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n00831 : Solved ⟨8,0x6048281209060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6048281209060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00829 : Solved ⟨7,0x48281209060503,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48281209060503,5,0x1000100000000000000000000⟩) (includeChild 80 n00830 (includeChild 96 n00831 (noneLeft _))) (by decide +kernel)
theorem n00833 : Solved ⟨8,0x6050281209060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6050281209060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00832 : Solved ⟨7,0x50281209060503,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50281209060503,5,0x1000000000000000000000000⟩) (includeChild 96 n00833 (noneLeft _)) (by decide +kernel)
theorem n00834 : Solved ⟨7,0x60281209060503,5,0x0⟩ :=
  fork (s:=⟨7,0x60281209060503,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00815 : Solved ⟨6,0x281209060503,6,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x281209060503,6,0x1000101160001000000000000⟩) (includeChild 48 n00816 (includeChild 65 n00826 (includeChild 66 n00827 (includeChild 68 n00828 (includeChild 72 n00829 (includeChild 80 n00832 (includeChild 96 n00834 (noneLeft _)))))))) (by decide +kernel)
theorem n00835 : Solved ⟨6,0x301209060503,6,0x1000101160000000000000000⟩ :=
  smaller 0x534120 0x6534201 5 (by decide +kernel)
theorem n00836 : Solved ⟨6,0x411209060503,6,0x1000101140000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00837 : Solved ⟨6,0x421209060503,6,0x1000101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00838 : Solved ⟨6,0x441209060503,6,0x1000101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00839 : Solved ⟨6,0x481209060503,6,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00840 : Solved ⟨6,0x501209060503,6,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00841 : Solved ⟨6,0x601209060503,6,0x0⟩ :=
  fork (s:=⟨6,0x601209060503,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00744 : Solved ⟨5,0x1209060503,7,0x1000101160001011601100000⟩ :=
  fork (s:=⟨5,0x1209060503,7,0x1000101160001011601100000⟩) (includeChild 20 n00745 (includeChild 24 n00746 (includeChild 33 n00801 (includeChild 34 n00802 (includeChild 36 n00803 (includeChild 40 n00815 (includeChild 48 n00835 (includeChild 65 n00836 (includeChild 66 n00837 (includeChild 68 n00838 (includeChild 72 n00839 (includeChild 80 n00840 (includeChild 96 n00841 (noneLeft _)))))))))))))) (by decide +kernel)
theorem n00842 : Solved ⟨5,0x1409060503,7,0x1000101160001011601000000⟩ :=
  smaller 0x43201 0x6543120 4 (by decide +kernel)
theorem n00844 : Solved ⟨6,0x211809060503,6,0x1000101160001011400000000⟩ :=
  smaller 0x453210 0x6453210 4 (by decide +kernel)
theorem n00845 : Solved ⟨6,0x221809060503,6,0x1000101160001011000000000⟩ :=
  smaller 0x453210 0x6453210 4 (by decide +kernel)
theorem n00846 : Solved ⟨6,0x241809060503,6,0x1000101160001010000000000⟩ :=
  smaller 0x453210 0x6453210 4 (by decide +kernel)
theorem n00849 : Solved ⟨8,0x4130281809060503,4,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n00850 : Solved ⟨8,0x4230281809060503,4,0x1000101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n00851 : Solved ⟨8,0x4430281809060503,4,0x1000101000000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n00852 : Solved ⟨8,0x4830281809060503,4,0x1000100000000000000000000⟩ :=
  smaller 0x72103654 0x6210543 7 (by decide +kernel)
theorem n00853 : Solved ⟨8,0x5030281809060503,4,0x1000000000000000000000000⟩ :=
  smaller 0x72103654 0x6210543 7 (by decide +kernel)
theorem n00854 : Solved ⟨8,0x6030281809060503,4,0x0⟩ :=
  smaller 0x76453210 0x6453210 7 (by decide +kernel)
theorem n00848 : Solved ⟨7,0x30281809060503,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x30281809060503,5,0x1000101160000000000000000⟩) (includeChild 65 n00849 (includeChild 66 n00850 (includeChild 68 n00851 (includeChild 72 n00852 (includeChild 80 n00853 (includeChild 96 n00854 (noneLeft _))))))) (by decide +kernel)
theorem n00855 : Solved ⟨7,0x41281809060503,5,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n00856 : Solved ⟨7,0x42281809060503,5,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n00857 : Solved ⟨7,0x44281809060503,5,0x1000101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n00859 : Solved ⟨8,0x5048281809060503,4,0x1000000000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n00860 : Solved ⟨8,0x6048281809060503,4,0x0⟩ :=
  smaller 0x76453210 0x6453210 7 (by decide +kernel)
theorem n00858 : Solved ⟨7,0x48281809060503,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48281809060503,5,0x1000100000000000000000000⟩) (includeChild 80 n00859 (includeChild 96 n00860 (noneLeft _))) (by decide +kernel)
theorem n00862 : Solved ⟨8,0x6050281809060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6050281809060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00861 : Solved ⟨7,0x50281809060503,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50281809060503,5,0x1000000000000000000000000⟩) (includeChild 96 n00862 (noneLeft _)) (by decide +kernel)
theorem n00863 : Solved ⟨7,0x60281809060503,5,0x0⟩ :=
  smaller 0x6453210 0x6453210 6 (by decide +kernel)
theorem n00847 : Solved ⟨6,0x281809060503,6,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x281809060503,6,0x1000101160001000000000000⟩) (includeChild 48 n00848 (includeChild 65 n00855 (includeChild 66 n00856 (includeChild 68 n00857 (includeChild 72 n00858 (includeChild 80 n00861 (includeChild 96 n00863 (noneLeft _)))))))) (by decide +kernel)
theorem n00865 : Solved ⟨7,0x41301809060503,5,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n00866 : Solved ⟨7,0x42301809060503,5,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n00867 : Solved ⟨7,0x44301809060503,5,0x1000101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n00868 : Solved ⟨7,0x48301809060503,5,0x1000100000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n00870 : Solved ⟨8,0x6050301809060503,4,0x0⟩ :=
  fork (s:=⟨8,0x6050301809060503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00869 : Solved ⟨7,0x50301809060503,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50301809060503,5,0x1000000000000000000000000⟩) (includeChild 96 n00870 (noneLeft _)) (by decide +kernel)
theorem n00871 : Solved ⟨7,0x60301809060503,5,0x0⟩ :=
  fork (s:=⟨7,0x60301809060503,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00864 : Solved ⟨6,0x301809060503,6,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x301809060503,6,0x1000101160000000000000000⟩) (includeChild 65 n00865 (includeChild 66 n00866 (includeChild 68 n00867 (includeChild 72 n00868 (includeChild 80 n00869 (includeChild 96 n00871 (noneLeft _))))))) (by decide +kernel)
theorem n00872 : Solved ⟨6,0x411809060503,6,0x1000101140000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00873 : Solved ⟨6,0x421809060503,6,0x1000101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00874 : Solved ⟨6,0x441809060503,6,0x1000101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00875 : Solved ⟨6,0x481809060503,6,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00876 : Solved ⟨6,0x501809060503,6,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n00877 : Solved ⟨6,0x601809060503,6,0x0⟩ :=
  fork (s:=⟨6,0x601809060503,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00843 : Solved ⟨5,0x1809060503,7,0x1000101160001011600000000⟩ :=
  fork (s:=⟨5,0x1809060503,7,0x1000101160001011600000000⟩) (includeChild 33 n00844 (includeChild 34 n00845 (includeChild 36 n00846 (includeChild 40 n00847 (includeChild 48 n00864 (includeChild 65 n00872 (includeChild 66 n00873 (includeChild 68 n00874 (includeChild 72 n00875 (includeChild 80 n00876 (includeChild 96 n00877 (noneLeft _)))))))))))) (by decide +kernel)
theorem n00878 : Solved ⟨5,0x2109060503,7,0x1000101160001011400000000⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n00879 : Solved ⟨5,0x2209060503,7,0x1000101160001011000000000⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n00880 : Solved ⟨5,0x2409060503,7,0x1000101160001010000000000⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n00881 : Solved ⟨5,0x2809060503,7,0x1000101160001000000000000⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n00883 : Solved ⟨6,0x413009060503,6,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n00884 : Solved ⟨6,0x423009060503,6,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n00885 : Solved ⟨6,0x443009060503,6,0x1000101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n00886 : Solved ⟨6,0x483009060503,6,0x1000100000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n00888 : Solved ⟨7,0x60503009060503,5,0x0⟩ :=
  fork (s:=⟨7,0x60503009060503,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00887 : Solved ⟨6,0x503009060503,6,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x503009060503,6,0x1000000000000000000000000⟩) (includeChild 96 n00888 (noneLeft _)) (by decide +kernel)
theorem n00889 : Solved ⟨6,0x603009060503,6,0x0⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n00882 : Solved ⟨5,0x3009060503,7,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x3009060503,7,0x1000101160000000000000000⟩) (includeChild 65 n00883 (includeChild 66 n00884 (includeChild 68 n00885 (includeChild 72 n00886 (includeChild 80 n00887 (includeChild 96 n00889 (noneLeft _))))))) (by decide +kernel)
theorem n00890 : Solved ⟨5,0x4109060503,7,0x1000101140000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n00891 : Solved ⟨5,0x4209060503,7,0x1000101100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n00892 : Solved ⟨5,0x4409060503,7,0x1000101000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n00893 : Solved ⟨5,0x4809060503,7,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n00894 : Solved ⟨5,0x5009060503,7,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n00895 : Solved ⟨5,0x6009060503,7,0x0⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n00896 : Solved ⟨4,0xa060503,8,0x1000101160001011601161000⟩ :=
  smaller 0x3120 0x6543201 3 (by decide +kernel)
theorem n00897 : Solved ⟨4,0xc060503,8,0x1000101160001011601160000⟩ :=
  smaller 0x3201 0x6543120 3 (by decide +kernel)
theorem n00898 : Solved ⟨4,0x11060503,8,0x1000101160001011601140000⟩ :=
  smaller 0x3210 0x6534210 3 (by decide +kernel)
theorem n00899 : Solved ⟨4,0x12060503,8,0x1000101160001011601100000⟩ :=
  smaller 0x3210 0x6534210 3 (by decide +kernel)
theorem n00900 : Solved ⟨4,0x14060503,8,0x1000101160001011601000000⟩ :=
  smaller 0x3210 0x6534210 3 (by decide +kernel)
theorem n00902 : Solved ⟨5,0x2118060503,7,0x1000101160001011400000000⟩ :=
  smaller 0x34210 0x6453210 3 (by decide +kernel)
theorem n00903 : Solved ⟨5,0x2218060503,7,0x1000101160001011000000000⟩ :=
  smaller 0x34210 0x6453210 3 (by decide +kernel)
theorem n00904 : Solved ⟨5,0x2418060503,7,0x1000101160001010000000000⟩ :=
  smaller 0x34210 0x6453210 3 (by decide +kernel)
theorem n00907 : Solved ⟨7,0x41302818060503,5,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n00908 : Solved ⟨7,0x42302818060503,5,0x1000101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n00909 : Solved ⟨7,0x44302818060503,5,0x1000101000000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n00910 : Solved ⟨7,0x48302818060503,5,0x1000100000000000000000000⟩ :=
  smaller 0x6210543 0x6210543 6 (by decide +kernel)
theorem n00911 : Solved ⟨7,0x50302818060503,5,0x1000000000000000000000000⟩ :=
  smaller 0x6453210 0x6534210 6 (by decide +kernel)
theorem n00912 : Solved ⟨7,0x60302818060503,5,0x0⟩ :=
  smaller 0x6534210 0x6453210 6 (by decide +kernel)
theorem n00906 : Solved ⟨6,0x302818060503,6,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x302818060503,6,0x1000101160000000000000000⟩) (includeChild 65 n00907 (includeChild 66 n00908 (includeChild 68 n00909 (includeChild 72 n00910 (includeChild 80 n00911 (includeChild 96 n00912 (noneLeft _))))))) (by decide +kernel)
theorem n00913 : Solved ⟨6,0x412818060503,6,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n00914 : Solved ⟨6,0x422818060503,6,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n00915 : Solved ⟨6,0x442818060503,6,0x1000101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n00917 : Solved ⟨7,0x50482818060503,5,0x1000000000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n00918 : Solved ⟨7,0x60482818060503,5,0x0⟩ :=
  smaller 0x6534210 0x6453210 6 (by decide +kernel)
theorem n00916 : Solved ⟨6,0x482818060503,6,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x482818060503,6,0x1000100000000000000000000⟩) (includeChild 80 n00917 (includeChild 96 n00918 (noneLeft _))) (by decide +kernel)
theorem n00920 : Solved ⟨7,0x60502818060503,5,0x0⟩ :=
  fork (s:=⟨7,0x60502818060503,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00919 : Solved ⟨6,0x502818060503,6,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x502818060503,6,0x1000000000000000000000000⟩) (includeChild 96 n00920 (noneLeft _)) (by decide +kernel)
theorem n00921 : Solved ⟨6,0x602818060503,6,0x0⟩ :=
  smaller 0x534210 0x6453210 5 (by decide +kernel)
theorem n00905 : Solved ⟨5,0x2818060503,7,0x1000101160001000000000000⟩ :=
  fork (s:=⟨5,0x2818060503,7,0x1000101160001000000000000⟩) (includeChild 48 n00906 (includeChild 65 n00913 (includeChild 66 n00914 (includeChild 68 n00915 (includeChild 72 n00916 (includeChild 80 n00919 (includeChild 96 n00921 (noneLeft _)))))))) (by decide +kernel)
theorem n00922 : Solved ⟨5,0x3018060503,7,0x1000101160000000000000000⟩ :=
  smaller 0x43210 0x6534210 4 (by decide +kernel)
theorem n00923 : Solved ⟨5,0x4118060503,7,0x1000101140000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n00924 : Solved ⟨5,0x4218060503,7,0x1000101100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n00925 : Solved ⟨5,0x4418060503,7,0x1000101000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n00926 : Solved ⟨5,0x4818060503,7,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n00927 : Solved ⟨5,0x5018060503,7,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n00928 : Solved ⟨5,0x6018060503,7,0x0⟩ :=
  fork (s:=⟨5,0x6018060503,7,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00901 : Solved ⟨4,0x18060503,8,0x1000101160001011600000000⟩ :=
  fork (s:=⟨4,0x18060503,8,0x1000101160001011600000000⟩) (includeChild 33 n00902 (includeChild 34 n00903 (includeChild 36 n00904 (includeChild 40 n00905 (includeChild 48 n00922 (includeChild 65 n00923 (includeChild 66 n00924 (includeChild 68 n00925 (includeChild 72 n00926 (includeChild 80 n00927 (includeChild 96 n00928 (noneLeft _)))))))))))) (by decide +kernel)
theorem n00929 : Solved ⟨4,0x21060503,8,0x1000101160001011400000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n00930 : Solved ⟨4,0x22060503,8,0x1000101160001011000000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n00931 : Solved ⟨4,0x24060503,8,0x1000101160001010000000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n00932 : Solved ⟨4,0x28060503,8,0x1000101160001000000000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n00933 : Solved ⟨4,0x30060503,8,0x1000101160000000000000000⟩ :=
  smaller 0x3210 0x6534210 3 (by decide +kernel)
theorem n00934 : Solved ⟨4,0x41060503,8,0x1000101140000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n00935 : Solved ⟨4,0x42060503,8,0x1000101100000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n00936 : Solved ⟨4,0x44060503,8,0x1000101000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n00937 : Solved ⟨4,0x48060503,8,0x1000100000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n00938 : Solved ⟨4,0x50060503,8,0x1000000000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n00939 : Solved ⟨4,0x60060503,8,0x0⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n00941 : Solved ⟨4,0xa090503,8,0x1000101160001011601161000⟩ :=
  smaller 0x1320 0x6542310 2 (by decide +kernel)
theorem n00942 : Solved ⟨4,0xc090503,8,0x1000101160001011601160000⟩ :=
  smaller 0x3201 0x6543120 3 (by decide +kernel)
theorem n00944 : Solved ⟨5,0x1211090503,7,0x1000101160001011601100000⟩ :=
  smaller 0x24310 0x6534210 3 (by decide +kernel)
theorem n00945 : Solved ⟨5,0x1411090503,7,0x1000101160001011601000000⟩ :=
  smaller 0x24310 0x6534210 3 (by decide +kernel)
theorem n00946 : Solved ⟨5,0x1811090503,7,0x1000101160001011600000000⟩ :=
  smaller 0x43120 0x6542310 4 (by decide +kernel)
theorem n00947 : Solved ⟨5,0x2111090503,7,0x1000101160001011400000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00952 : Solved ⟨9,0x413028242211090503,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00956 : Solved ⟨12,0x504844423028242211090503,0,0x1000000000000000000000000⟩ :=
  identify 272 0xfedcb73a62951840 0x4321650 (by decide +kernel)
theorem n00957 : Solved ⟨12,0x604844423028242211090503,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n00955 : Solved ⟨11,0x4844423028242211090503,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨11,0x4844423028242211090503,1,0x1000100000000000000000000⟩) (includeChild 80 n00956 (includeChild 96 n00957 (noneLeft _))) (by decide +kernel)
theorem n00958 : Solved ⟨11,0x5044423028242211090503,1,0x1000000000000000000000000⟩ :=
  smaller 0xa9867542310 0x6534210 10 (by decide +kernel)
theorem n00959 : Solved ⟨11,0x6044423028242211090503,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n00954 : Solved ⟨10,0x44423028242211090503,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x44423028242211090503,2,0x1000101000000000000000000⟩) (includeChild 72 n00955 (includeChild 80 n00958 (includeChild 96 n00959 (noneLeft _)))) (by decide +kernel)
theorem n00960 : Solved ⟨10,0x48423028242211090503,2,0x1000100000000000000000000⟩ :=
  smaller 0x9875643120 0x6542310 9 (by decide +kernel)
theorem n00961 : Solved ⟨10,0x50423028242211090503,2,0x1000000000000000000000000⟩ :=
  smaller 0x9867542310 0x6534210 9 (by decide +kernel)
theorem n00962 : Solved ⟨10,0x60423028242211090503,2,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n00953 : Solved ⟨9,0x423028242211090503,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x423028242211090503,3,0x1000101100000000000000000⟩) (includeChild 68 n00954 (includeChild 72 n00960 (includeChild 80 n00961 (includeChild 96 n00962 (noneLeft _))))) (by decide +kernel)
theorem n00963 : Solved ⟨9,0x443028242211090503,3,0x1000101000000000000000000⟩ :=
  smaller 0x876453201 0x6543120 8 (by decide +kernel)
theorem n00964 : Solved ⟨9,0x483028242211090503,3,0x1000100000000000000000000⟩ :=
  smaller 0x875643120 0x6542310 8 (by decide +kernel)
theorem n00965 : Solved ⟨9,0x503028242211090503,3,0x1000000000000000000000000⟩ :=
  smaller 0x867542310 0x6534210 8 (by decide +kernel)
theorem n00966 : Solved ⟨9,0x603028242211090503,3,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n00951 : Solved ⟨8,0x3028242211090503,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x3028242211090503,4,0x1000101160000000000000000⟩) (includeChild 65 n00952 (includeChild 66 n00953 (includeChild 68 n00963 (includeChild 72 n00964 (includeChild 80 n00965 (includeChild 96 n00966 (noneLeft _))))))) (by decide +kernel)
theorem n00967 : Solved ⟨8,0x4128242211090503,4,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00971 : Solved ⟨11,0x5048444228242211090503,1,0x1000000000000000000000000⟩ :=
  smaller 0x654a9873210 0x5643210 7 (by decide +kernel)
theorem n00972 : Solved ⟨11,0x6048444228242211090503,1,0x0⟩ :=
  smaller 0x3692581a470 0x4325601 3 (by decide +kernel)
theorem n00970 : Solved ⟨10,0x48444228242211090503,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x48444228242211090503,2,0x1000100000000000000000000⟩) (includeChild 80 n00971 (includeChild 96 n00972 (noneLeft _))) (by decide +kernel)
theorem n00974 : Solved ⟨11,0x6050444228242211090503,1,0x0⟩ :=
  smaller 0x9362581a470 0x4325601 3 (by decide +kernel)
theorem n00973 : Solved ⟨10,0x50444228242211090503,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x50444228242211090503,2,0x1000000000000000000000000⟩) (includeChild 96 n00974 (noneLeft _)) (by decide +kernel)
theorem n00975 : Solved ⟨10,0x60444228242211090503,2,0x0⟩ :=
  smaller 0x3625819470 0x4325601 3 (by decide +kernel)
theorem n00969 : Solved ⟨9,0x444228242211090503,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x444228242211090503,3,0x1000101000000000000000000⟩) (includeChild 72 n00970 (includeChild 80 n00973 (includeChild 96 n00975 (noneLeft _)))) (by decide +kernel)
theorem n00976 : Solved ⟨9,0x484228242211090503,3,0x1000100000000000000000000⟩ :=
  smaller 0x875643120 0x6542310 8 (by decide +kernel)
theorem n00978 : Solved ⟨10,0x60504228242211090503,2,0x0⟩ :=
  smaller 0x8362519470 0x4325601 3 (by decide +kernel)
theorem n00977 : Solved ⟨9,0x504228242211090503,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x504228242211090503,3,0x1000000000000000000000000⟩) (includeChild 96 n00978 (noneLeft _)) (by decide +kernel)
theorem n00979 : Solved ⟨9,0x604228242211090503,3,0x0⟩ :=
  smaller 0x362518470 0x4325601 3 (by decide +kernel)
theorem n00968 : Solved ⟨8,0x4228242211090503,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x4228242211090503,4,0x1000101100000000000000000⟩) (includeChild 68 n00969 (includeChild 72 n00976 (includeChild 80 n00977 (includeChild 96 n00979 (noneLeft _))))) (by decide +kernel)
theorem n00980 : Solved ⟨8,0x4428242211090503,4,0x1000101000000000000000000⟩ :=
  smaller 0x76453201 0x6543120 7 (by decide +kernel)
theorem n00981 : Solved ⟨8,0x4828242211090503,4,0x1000100000000000000000000⟩ :=
  smaller 0x75643120 0x6542310 7 (by decide +kernel)
theorem n00983 : Solved ⟨9,0x605028242211090503,3,0x0⟩ :=
  fork (s:=⟨9,0x605028242211090503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00982 : Solved ⟨8,0x5028242211090503,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5028242211090503,4,0x1000000000000000000000000⟩) (includeChild 96 n00983 (noneLeft _)) (by decide +kernel)
theorem n00984 : Solved ⟨8,0x6028242211090503,4,0x0⟩ :=
  fork (s:=⟨8,0x6028242211090503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00950 : Solved ⟨7,0x28242211090503,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x28242211090503,5,0x1000101160001000000000000⟩) (includeChild 48 n00951 (includeChild 65 n00967 (includeChild 66 n00968 (includeChild 68 n00980 (includeChild 72 n00981 (includeChild 80 n00982 (includeChild 96 n00984 (noneLeft _)))))))) (by decide +kernel)
theorem n00985 : Solved ⟨7,0x30242211090503,5,0x1000101160000000000000000⟩ :=
  smaller 0x6542310 0x6534210 6 (by decide +kernel)
theorem n00986 : Solved ⟨7,0x41242211090503,5,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n00989 : Solved ⟨9,0x484442242211090503,3,0x1000100000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n00990 : Solved ⟨9,0x504442242211090503,3,0x1000000000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n00991 : Solved ⟨9,0x604442242211090503,3,0x0⟩ :=
  smaller 0x325718460 0x4325601 3 (by decide +kernel)
theorem n00988 : Solved ⟨8,0x4442242211090503,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x4442242211090503,4,0x1000101000000000000000000⟩) (includeChild 72 n00989 (includeChild 80 n00990 (includeChild 96 n00991 (noneLeft _)))) (by decide +kernel)
theorem n00993 : Solved ⟨9,0x504842242211090503,3,0x1000000000000000000000000⟩ :=
  smaller 0x548763120 0x5642310 6 (by decide +kernel)
theorem n00994 : Solved ⟨9,0x604842242211090503,3,0x0⟩ :=
  smaller 0x372518460 0x4325601 3 (by decide +kernel)
theorem n00992 : Solved ⟨8,0x4842242211090503,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4842242211090503,4,0x1000100000000000000000000⟩) (includeChild 80 n00993 (includeChild 96 n00994 (noneLeft _))) (by decide +kernel)
theorem n00995 : Solved ⟨8,0x5042242211090503,4,0x1000000000000000000000000⟩ :=
  smaller 0x76542310 0x6534210 7 (by decide +kernel)
theorem n00996 : Solved ⟨8,0x6042242211090503,4,0x0⟩ :=
  smaller 0x32517460 0x4325601 3 (by decide +kernel)
theorem n00987 : Solved ⟨7,0x42242211090503,5,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x42242211090503,5,0x1000101100000000000000000⟩) (includeChild 68 n00988 (includeChild 72 n00992 (includeChild 80 n00995 (includeChild 96 n00996 (noneLeft _))))) (by decide +kernel)
theorem n00997 : Solved ⟨7,0x44242211090503,5,0x1000101000000000000000000⟩ :=
  smaller 0x6453201 0x6543120 6 (by decide +kernel)
theorem n01000 : Solved ⟨9,0x605048242211090503,3,0x0⟩ :=
  fork (s:=⟨9,0x605048242211090503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00999 : Solved ⟨8,0x5048242211090503,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5048242211090503,4,0x1000000000000000000000000⟩) (includeChild 96 n01000 (noneLeft _)) (by decide +kernel)
theorem n01001 : Solved ⟨8,0x6048242211090503,4,0x0⟩ :=
  fork (s:=⟨8,0x6048242211090503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00998 : Solved ⟨7,0x48242211090503,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48242211090503,5,0x1000100000000000000000000⟩) (includeChild 80 n00999 (includeChild 96 n01001 (noneLeft _))) (by decide +kernel)
theorem n01002 : Solved ⟨7,0x50242211090503,5,0x1000000000000000000000000⟩ :=
  smaller 0x6542310 0x6534210 6 (by decide +kernel)
theorem n01003 : Solved ⟨7,0x60242211090503,5,0x0⟩ :=
  fork (s:=⟨7,0x60242211090503,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00949 : Solved ⟨6,0x242211090503,6,0x1000101160001010000000000⟩ :=
  fork (s:=⟨6,0x242211090503,6,0x1000101160001010000000000⟩) (includeChild 40 n00950 (includeChild 48 n00985 (includeChild 65 n00986 (includeChild 66 n00987 (includeChild 68 n00997 (includeChild 72 n00998 (includeChild 80 n01002 (includeChild 96 n01003 (noneLeft _))))))))) (by decide +kernel)
theorem n01004 : Solved ⟨6,0x282211090503,6,0x1000101160001000000000000⟩ :=
  smaller 0x543120 0x6542310 5 (by decide +kernel)
theorem n01005 : Solved ⟨6,0x302211090503,6,0x1000101160000000000000000⟩ :=
  smaller 0x542310 0x6534210 5 (by decide +kernel)
theorem n01006 : Solved ⟨6,0x412211090503,6,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01008 : Solved ⟨7,0x44422211090503,5,0x1000101000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n01009 : Solved ⟨7,0x48422211090503,5,0x1000100000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n01010 : Solved ⟨7,0x50422211090503,5,0x1000000000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n01011 : Solved ⟨7,0x60422211090503,5,0x0⟩ :=
  smaller 0x3216450 0x4325601 3 (by decide +kernel)
theorem n01007 : Solved ⟨6,0x422211090503,6,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x422211090503,6,0x1000101100000000000000000⟩) (includeChild 68 n01008 (includeChild 72 n01009 (includeChild 80 n01010 (includeChild 96 n01011 (noneLeft _))))) (by decide +kernel)
theorem n01013 : Solved ⟨7,0x48442211090503,5,0x1000100000000000000000000⟩ :=
  smaller 0x4653201 0x5643120 5 (by decide +kernel)
theorem n01014 : Solved ⟨7,0x50442211090503,5,0x1000000000000000000000000⟩ :=
  smaller 0x6542310 0x6534210 6 (by decide +kernel)
theorem n01015 : Solved ⟨7,0x60442211090503,5,0x0⟩ :=
  fork (s:=⟨7,0x60442211090503,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01012 : Solved ⟨6,0x442211090503,6,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x442211090503,6,0x1000101000000000000000000⟩) (includeChild 72 n01013 (includeChild 80 n01014 (includeChild 96 n01015 (noneLeft _)))) (by decide +kernel)
theorem n01016 : Solved ⟨6,0x482211090503,6,0x1000100000000000000000000⟩ :=
  smaller 0x543120 0x6542310 5 (by decide +kernel)
theorem n01017 : Solved ⟨6,0x502211090503,6,0x1000000000000000000000000⟩ :=
  smaller 0x542310 0x6534210 5 (by decide +kernel)
theorem n01018 : Solved ⟨6,0x602211090503,6,0x0⟩ :=
  fork (s:=⟨6,0x602211090503,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00948 : Solved ⟨5,0x2211090503,7,0x1000101160001011000000000⟩ :=
  fork (s:=⟨5,0x2211090503,7,0x1000101160001011000000000⟩) (includeChild 36 n00949 (includeChild 40 n01004 (includeChild 48 n01005 (includeChild 65 n01006 (includeChild 66 n01007 (includeChild 68 n01012 (includeChild 72 n01016 (includeChild 80 n01017 (includeChild 96 n01018 (noneLeft _)))))))))) (by decide +kernel)
theorem n01019 : Solved ⟨5,0x2411090503,7,0x1000101160001010000000000⟩ :=
  smaller 0x43201 0x6543120 4 (by decide +kernel)
theorem n01020 : Solved ⟨5,0x2811090503,7,0x1000101160001000000000000⟩ :=
  smaller 0x43120 0x6542310 4 (by decide +kernel)
theorem n01021 : Solved ⟨5,0x3011090503,7,0x1000101160000000000000000⟩ :=
  smaller 0x42310 0x6534210 4 (by decide +kernel)
theorem n01022 : Solved ⟨5,0x4111090503,7,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01023 : Solved ⟨5,0x4211090503,7,0x1000101100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01024 : Solved ⟨5,0x4411090503,7,0x1000101000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01025 : Solved ⟨5,0x4811090503,7,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01026 : Solved ⟨5,0x5011090503,7,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01027 : Solved ⟨5,0x6011090503,7,0x0⟩ :=
  fork (s:=⟨5,0x6011090503,7,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n00943 : Solved ⟨4,0x11090503,8,0x1000101160001011601140000⟩ :=
  fork (s:=⟨4,0x11090503,8,0x1000101160001011601140000⟩) (includeChild 18 n00944 (includeChild 20 n00945 (includeChild 24 n00946 (includeChild 33 n00947 (includeChild 34 n00948 (includeChild 36 n01019 (includeChild 40 n01020 (includeChild 48 n01021 (includeChild 65 n01022 (includeChild 66 n01023 (includeChild 68 n01024 (includeChild 72 n01025 (includeChild 80 n01026 (includeChild 96 n01027 (noneLeft _))))))))))))))) (by decide +kernel)
theorem n01031 : Solved ⟨7,0x21181412090503,5,0x1000101160001011400000000⟩ :=
  smaller 0x5436210 0x6453210 3 (by decide +kernel)
theorem n01035 : Solved ⟨10,0x30282422181412090503,2,0x1000101160000000000000000⟩ :=
  smaller 0x8527419630 0x6325401 3 (by decide +kernel)
theorem n01036 : Solved ⟨10,0x41282422181412090503,2,0x1000101140000000000000000⟩ :=
  smaller 0x8769543210 0x5643210 6 (by decide +kernel)
theorem n01037 : Solved ⟨10,0x42282422181412090503,2,0x1000101100000000000000000⟩ :=
  smaller 0x9852741630 0x6325401 9 (by decide +kernel)
theorem n01038 : Solved ⟨10,0x44282422181412090503,2,0x1000101000000000000000000⟩ :=
  smaller 0x9867534201 0x6543120 9 (by decide +kernel)
theorem n01039 : Solved ⟨10,0x48282422181412090503,2,0x1000100000000000000000000⟩ :=
  smaller 0x9786453120 0x6542310 9 (by decide +kernel)
theorem n01040 : Solved ⟨10,0x50282422181412090503,2,0x1000000000000000000000000⟩ :=
  smaller 0x9852741630 0x6325401 9 (by decide +kernel)
theorem n01041 : Solved ⟨10,0x60282422181412090503,2,0x0⟩ :=
  smaller 0x9543876210 0x6453210 9 (by decide +kernel)
theorem n01034 : Solved ⟨9,0x282422181412090503,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨9,0x282422181412090503,3,0x1000101160001000000000000⟩) (includeChild 48 n01035 (includeChild 65 n01036 (includeChild 66 n01037 (includeChild 68 n01038 (includeChild 72 n01039 (includeChild 80 n01040 (includeChild 96 n01041 (noneLeft _)))))))) (by decide +kernel)
theorem n01042 : Solved ⟨9,0x302422181412090503,3,0x1000101160000000000000000⟩ :=
  smaller 0x527418630 0x6325401 3 (by decide +kernel)
theorem n01043 : Solved ⟨9,0x412422181412090503,3,0x1000101140000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n01044 : Solved ⟨9,0x422422181412090503,3,0x1000101100000000000000000⟩ :=
  smaller 0x852741630 0x6325401 8 (by decide +kernel)
theorem n01045 : Solved ⟨9,0x442422181412090503,3,0x1000101000000000000000000⟩ :=
  smaller 0x867534201 0x6543120 8 (by decide +kernel)
theorem n01047 : Solved ⟨10,0x50482422181412090503,2,0x1000000000000000000000000⟩ :=
  smaller 0x8952741630 0x6325401 8 (by decide +kernel)
theorem n01048 : Solved ⟨10,0x60482422181412090503,2,0x0⟩ :=
  fork (s:=⟨10,0x60482422181412090503,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01046 : Solved ⟨9,0x482422181412090503,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x482422181412090503,3,0x1000100000000000000000000⟩) (includeChild 80 n01047 (includeChild 96 n01048 (noneLeft _))) (by decide +kernel)
theorem n01049 : Solved ⟨9,0x502422181412090503,3,0x1000000000000000000000000⟩ :=
  smaller 0x852741630 0x6325401 8 (by decide +kernel)
theorem n01050 : Solved ⟨9,0x602422181412090503,3,0x0⟩ :=
  smaller 0x852741630 0x6325401 8 (by decide +kernel)
theorem n01033 : Solved ⟨8,0x2422181412090503,4,0x1000101160001010000000000⟩ :=
  fork (s:=⟨8,0x2422181412090503,4,0x1000101160001010000000000⟩) (includeChild 40 n01034 (includeChild 48 n01042 (includeChild 65 n01043 (includeChild 66 n01044 (includeChild 68 n01045 (includeChild 72 n01046 (includeChild 80 n01049 (includeChild 96 n01050 (noneLeft _))))))))) (by decide +kernel)
theorem n01051 : Solved ⟨8,0x2822181412090503,4,0x1000101160001000000000000⟩ :=
  smaller 0x76453120 0x6542310 7 (by decide +kernel)
theorem n01052 : Solved ⟨8,0x3022181412090503,4,0x1000101160000000000000000⟩ :=
  smaller 0x52417630 0x6325401 3 (by decide +kernel)
theorem n01053 : Solved ⟨8,0x4122181412090503,4,0x1000101140000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n01054 : Solved ⟨8,0x4222181412090503,4,0x1000101100000000000000000⟩ :=
  smaller 0x52413760 0x3246501 3 (by decide +kernel)
theorem n01056 : Solved ⟨9,0x484422181412090503,3,0x1000100000000000000000000⟩ :=
  smaller 0x687534201 0x5643120 7 (by decide +kernel)
theorem n01057 : Solved ⟨9,0x504422181412090503,3,0x1000000000000000000000000⟩ :=
  smaller 0x687534201 0x5643120 7 (by decide +kernel)
theorem n01058 : Solved ⟨9,0x604422181412090503,3,0x0⟩ :=
  fork (s:=⟨9,0x604422181412090503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01055 : Solved ⟨8,0x4422181412090503,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x4422181412090503,4,0x1000101000000000000000000⟩) (includeChild 72 n01056 (includeChild 80 n01057 (includeChild 96 n01058 (noneLeft _)))) (by decide +kernel)
theorem n01059 : Solved ⟨8,0x4822181412090503,4,0x1000100000000000000000000⟩ :=
  smaller 0x76453120 0x6542310 7 (by decide +kernel)
theorem n01060 : Solved ⟨8,0x5022181412090503,4,0x1000000000000000000000000⟩ :=
  smaller 0x76210543 0x6503214 7 (by decide +kernel)
theorem n01061 : Solved ⟨8,0x6022181412090503,4,0x0⟩ :=
  fork (s:=⟨8,0x6022181412090503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01032 : Solved ⟨7,0x22181412090503,5,0x1000101160001011000000000⟩ :=
  fork (s:=⟨7,0x22181412090503,5,0x1000101160001011000000000⟩) (includeChild 36 n01033 (includeChild 40 n01051 (includeChild 48 n01052 (includeChild 65 n01053 (includeChild 66 n01054 (includeChild 68 n01055 (includeChild 72 n01059 (includeChild 80 n01060 (includeChild 96 n01061 (noneLeft _)))))))))) (by decide +kernel)
theorem n01062 : Solved ⟨7,0x24181412090503,5,0x1000101160001010000000000⟩ :=
  smaller 0x6534201 0x6543120 6 (by decide +kernel)
theorem n01063 : Solved ⟨7,0x28181412090503,5,0x1000101160001000000000000⟩ :=
  smaller 0x6453120 0x6542310 6 (by decide +kernel)
theorem n01064 : Solved ⟨7,0x30181412090503,5,0x1000101160000000000000000⟩ :=
  smaller 0x6210543 0x6503214 6 (by decide +kernel)
theorem n01065 : Solved ⟨7,0x41181412090503,5,0x1000101140000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n01066 : Solved ⟨7,0x42181412090503,5,0x1000101100000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n01067 : Solved ⟨7,0x44181412090503,5,0x1000101000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n01068 : Solved ⟨7,0x48181412090503,5,0x1000100000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n01069 : Solved ⟨7,0x50181412090503,5,0x1000000000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n01070 : Solved ⟨7,0x60181412090503,5,0x0⟩ :=
  fork (s:=⟨7,0x60181412090503,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01030 : Solved ⟨6,0x181412090503,6,0x1000101160001011600000000⟩ :=
  fork (s:=⟨6,0x181412090503,6,0x1000101160001011600000000⟩) (includeChild 33 n01031 (includeChild 34 n01032 (includeChild 36 n01062 (includeChild 40 n01063 (includeChild 48 n01064 (includeChild 65 n01065 (includeChild 66 n01066 (includeChild 68 n01067 (includeChild 72 n01068 (includeChild 80 n01069 (includeChild 96 n01070 (noneLeft _)))))))))))) (by decide +kernel)
theorem n01071 : Solved ⟨6,0x211412090503,6,0x1000101160001011400000000⟩ :=
  smaller 0x435210 0x6453210 3 (by decide +kernel)
theorem n01073 : Solved ⟨7,0x24221412090503,5,0x1000101160001010000000000⟩ :=
  smaller 0x2641530 0x6325401 5 (by decide +kernel)
theorem n01075 : Solved ⟨8,0x3028221412090503,4,0x1000101160000000000000000⟩ :=
  smaller 0x62417530 0x6325401 3 (by decide +kernel)
theorem n01076 : Solved ⟨8,0x4128221412090503,4,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n01077 : Solved ⟨8,0x4228221412090503,4,0x1000101100000000000000000⟩ :=
  smaller 0x76241530 0x6325401 7 (by decide +kernel)
theorem n01080 : Solved ⟨10,0x50484428221412090503,2,0x1000000000000000000000000⟩ :=
  smaller 0x6598734201 0x5643120 7 (by decide +kernel)
theorem n01081 : Solved ⟨10,0x60484428221412090503,2,0x0⟩ :=
  smaller 0x9784365120 0x6452310 9 (by decide +kernel)
theorem n01079 : Solved ⟨9,0x484428221412090503,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x484428221412090503,3,0x1000100000000000000000000⟩) (includeChild 80 n01080 (includeChild 96 n01081 (noneLeft _))) (by decide +kernel)
theorem n01082 : Solved ⟨9,0x504428221412090503,3,0x1000000000000000000000000⟩ :=
  smaller 0x652308741 0x5316402 3 (by decide +kernel)
theorem n01083 : Solved ⟨9,0x604428221412090503,3,0x0⟩ :=
  fork (s:=⟨9,0x604428221412090503,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01078 : Solved ⟨8,0x4428221412090503,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x4428221412090503,4,0x1000101000000000000000000⟩) (includeChild 72 n01079 (includeChild 80 n01082 (includeChild 96 n01083 (noneLeft _)))) (by decide +kernel)
theorem n01084 : Solved ⟨8,0x4828221412090503,4,0x1000100000000000000000000⟩ :=
  smaller 0x74365120 0x6452310 7 (by decide +kernel)
theorem n01085 : Solved ⟨8,0x5028221412090503,4,0x1000000000000000000000000⟩ :=
  smaller 0x76241530 0x6325401 7 (by decide +kernel)
theorem n01086 : Solved ⟨8,0x6028221412090503,4,0x0⟩ :=
  smaller 0x74365120 0x6452310 7 (by decide +kernel)
theorem n01074 : Solved ⟨7,0x28221412090503,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x28221412090503,5,0x1000101160001000000000000⟩) (includeChild 48 n01075 (includeChild 65 n01076 (includeChild 66 n01077 (includeChild 68 n01078 (includeChild 72 n01084 (includeChild 80 n01085 (includeChild 96 n01086 (noneLeft _)))))))) (by decide +kernel)
theorem n01087 : Solved ⟨7,0x30221412090503,5,0x1000101160000000000000000⟩ :=
  smaller 0x2416530 0x6325401 3 (by decide +kernel)
theorem n01088 : Solved ⟨7,0x41221412090503,5,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n01089 : Solved ⟨7,0x42221412090503,5,0x1000101100000000000000000⟩ :=
  smaller 0x6241530 0x6325401 6 (by decide +kernel)
theorem n01091 : Solved ⟨8,0x4844221412090503,4,0x1000100000000000000000000⟩ :=
  smaller 0x57634201 0x5643120 6 (by decide +kernel)
theorem n01092 : Solved ⟨8,0x5044221412090503,4,0x1000000000000000000000000⟩ :=
  smaller 0x57634201 0x5643120 6 (by decide +kernel)
theorem n01093 : Solved ⟨8,0x6044221412090503,4,0x0⟩ :=
  fork (s:=⟨8,0x6044221412090503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01090 : Solved ⟨7,0x44221412090503,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x44221412090503,5,0x1000101000000000000000000⟩) (includeChild 72 n01091 (includeChild 80 n01092 (includeChild 96 n01093 (noneLeft _)))) (by decide +kernel)
theorem n01095 : Solved ⟨8,0x5048221412090503,4,0x1000000000000000000000000⟩ :=
  smaller 0x67241530 0x6325401 6 (by decide +kernel)
theorem n01096 : Solved ⟨8,0x6048221412090503,4,0x0⟩ :=
  fork (s:=⟨8,0x6048221412090503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01094 : Solved ⟨7,0x48221412090503,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48221412090503,5,0x1000100000000000000000000⟩) (includeChild 80 n01095 (includeChild 96 n01096 (noneLeft _))) (by decide +kernel)
theorem n01097 : Solved ⟨7,0x50221412090503,5,0x1000000000000000000000000⟩ :=
  smaller 0x6241530 0x6325401 6 (by decide +kernel)
theorem n01098 : Solved ⟨7,0x60221412090503,5,0x0⟩ :=
  smaller 0x6241530 0x6325401 6 (by decide +kernel)
theorem n01072 : Solved ⟨6,0x221412090503,6,0x1000101160001011000000000⟩ :=
  fork (s:=⟨6,0x221412090503,6,0x1000101160001011000000000⟩) (includeChild 36 n01073 (includeChild 40 n01074 (includeChild 48 n01087 (includeChild 65 n01088 (includeChild 66 n01089 (includeChild 68 n01090 (includeChild 72 n01094 (includeChild 80 n01097 (includeChild 96 n01098 (noneLeft _)))))))))) (by decide +kernel)
theorem n01099 : Solved ⟨6,0x241412090503,6,0x1000101160001010000000000⟩ :=
  smaller 0x534201 0x6543120 5 (by decide +kernel)
theorem n01102 : Solved ⟨8,0x4130281412090503,4,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n01103 : Solved ⟨8,0x4230281412090503,4,0x1000101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n01104 : Solved ⟨8,0x4430281412090503,4,0x1000101000000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n01106 : Solved ⟨9,0x504830281412090503,3,0x1000000000000000000000000⟩ :=
  smaller 0x782510643 0x6305214 7 (by decide +kernel)
theorem n01107 : Solved ⟨9,0x604830281412090503,3,0x0⟩ :=
  smaller 0x436108752 0x4216503 3 (by decide +kernel)
theorem n01105 : Solved ⟨8,0x4830281412090503,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x4830281412090503,4,0x1000100000000000000000000⟩) (includeChild 80 n01106 (includeChild 96 n01107 (noneLeft _))) (by decide +kernel)
theorem n01108 : Solved ⟨8,0x5030281412090503,4,0x1000000000000000000000000⟩ :=
  smaller 0x72510643 0x6305214 7 (by decide +kernel)
theorem n01109 : Solved ⟨8,0x6030281412090503,4,0x0⟩ :=
  smaller 0x72510643 0x6305214 7 (by decide +kernel)
theorem n01101 : Solved ⟨7,0x30281412090503,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x30281412090503,5,0x1000101160000000000000000⟩) (includeChild 65 n01102 (includeChild 66 n01103 (includeChild 68 n01104 (includeChild 72 n01105 (includeChild 80 n01108 (includeChild 96 n01109 (noneLeft _))))))) (by decide +kernel)
theorem n01110 : Solved ⟨7,0x41281412090503,5,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n01111 : Solved ⟨7,0x42281412090503,5,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n01112 : Solved ⟨7,0x44281412090503,5,0x1000101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n01114 : Solved ⟨8,0x5048281412090503,4,0x1000000000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n01115 : Solved ⟨8,0x6048281412090503,4,0x0⟩ :=
  smaller 0x43107652 0x4216503 3 (by decide +kernel)
theorem n01113 : Solved ⟨7,0x48281412090503,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48281412090503,5,0x1000100000000000000000000⟩) (includeChild 80 n01114 (includeChild 96 n01115 (noneLeft _))) (by decide +kernel)
theorem n01117 : Solved ⟨8,0x6050281412090503,4,0x0⟩ :=
  fork (s:=⟨8,0x6050281412090503,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01116 : Solved ⟨7,0x50281412090503,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50281412090503,5,0x1000000000000000000000000⟩) (includeChild 96 n01117 (noneLeft _)) (by decide +kernel)
theorem n01118 : Solved ⟨7,0x60281412090503,5,0x0⟩ :=
  fork (s:=⟨7,0x60281412090503,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01100 : Solved ⟨6,0x281412090503,6,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x281412090503,6,0x1000101160001000000000000⟩) (includeChild 48 n01101 (includeChild 65 n01110 (includeChild 66 n01111 (includeChild 68 n01112 (includeChild 72 n01113 (includeChild 80 n01116 (includeChild 96 n01118 (noneLeft _)))))))) (by decide +kernel)
theorem n01120 : Solved ⟨7,0x41301412090503,5,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n01121 : Solved ⟨7,0x42301412090503,5,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n01122 : Solved ⟨7,0x44301412090503,5,0x1000101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n01123 : Solved ⟨7,0x48301412090503,5,0x1000100000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n01124 : Solved ⟨7,0x50301412090503,5,0x1000000000000000000000000⟩ :=
  smaller 0x6210543 0x6305214 6 (by decide +kernel)
theorem n01125 : Solved ⟨7,0x60301412090503,5,0x0⟩ :=
  smaller 0x6210543 0x6305214 6 (by decide +kernel)
theorem n01119 : Solved ⟨6,0x301412090503,6,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x301412090503,6,0x1000101160000000000000000⟩) (includeChild 65 n01120 (includeChild 66 n01121 (includeChild 68 n01122 (includeChild 72 n01123 (includeChild 80 n01124 (includeChild 96 n01125 (noneLeft _))))))) (by decide +kernel)
theorem n01126 : Solved ⟨6,0x411412090503,6,0x1000101140000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n01127 : Solved ⟨6,0x421412090503,6,0x1000101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n01128 : Solved ⟨6,0x441412090503,6,0x1000101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n01129 : Solved ⟨6,0x481412090503,6,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n01130 : Solved ⟨6,0x501412090503,6,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n01131 : Solved ⟨6,0x601412090503,6,0x0⟩ :=
  fork (s:=⟨6,0x601412090503,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01029 : Solved ⟨5,0x1412090503,7,0x1000101160001011601000000⟩ :=
  fork (s:=⟨5,0x1412090503,7,0x1000101160001011601000000⟩) (includeChild 24 n01030 (includeChild 33 n01071 (includeChild 34 n01072 (includeChild 36 n01099 (includeChild 40 n01100 (includeChild 48 n01119 (includeChild 65 n01126 (includeChild 66 n01127 (includeChild 68 n01128 (includeChild 72 n01129 (includeChild 80 n01130 (includeChild 96 n01131 (noneLeft _))))))))))))) (by decide +kernel)
theorem n01132 : Solved ⟨5,0x1812090503,7,0x1000101160001011600000000⟩ :=
  smaller 0x43120 0x6542310 4 (by decide +kernel)
theorem n01133 : Solved ⟨5,0x2112090503,7,0x1000101160001011400000000⟩ :=
  smaller 0x34210 0x6453210 3 (by decide +kernel)
theorem n01135 : Solved ⟨6,0x242212090503,6,0x1000101160001010000000000⟩ :=
  smaller 0x354210 0x6453210 4 (by decide +kernel)
theorem n01136 : Solved ⟨6,0x282212090503,6,0x1000101160001000000000000⟩ :=
  smaller 0x354210 0x6453210 4 (by decide +kernel)
theorem n01137 : Solved ⟨6,0x302212090503,6,0x1000101160000000000000000⟩ :=
  smaller 0x215430 0x6325401 3 (by decide +kernel)
theorem n01138 : Solved ⟨6,0x412212090503,6,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n01139 : Solved ⟨6,0x422212090503,6,0x1000101100000000000000000⟩ :=
  smaller 0x521430 0x6325401 5 (by decide +kernel)
theorem n01141 : Solved ⟨7,0x48442212090503,5,0x1000100000000000000000000⟩ :=
  smaller 0x4365201 0x5463120 4 (by decide +kernel)
theorem n01143 : Solved ⟨8,0x6050442212090503,4,0x0⟩ :=
  smaller 0x57621430 0x6325401 6 (by decide +kernel)
theorem n01142 : Solved ⟨7,0x50442212090503,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50442212090503,5,0x1000000000000000000000000⟩) (includeChild 96 n01143 (noneLeft _)) (by decide +kernel)
theorem n01144 : Solved ⟨7,0x60442212090503,5,0x0⟩ :=
  smaller 0x6534210 0x6453210 6 (by decide +kernel)
theorem n01140 : Solved ⟨6,0x442212090503,6,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x442212090503,6,0x1000101000000000000000000⟩) (includeChild 72 n01141 (includeChild 80 n01142 (includeChild 96 n01144 (noneLeft _)))) (by decide +kernel)
theorem n01145 : Solved ⟨6,0x482212090503,6,0x1000100000000000000000000⟩ :=
  smaller 0x543120 0x6542310 5 (by decide +kernel)
theorem n01146 : Solved ⟨6,0x502212090503,6,0x1000000000000000000000000⟩ :=
  smaller 0x521430 0x6325401 5 (by decide +kernel)
theorem n01147 : Solved ⟨6,0x602212090503,6,0x0⟩ :=
  smaller 0x534210 0x6453210 5 (by decide +kernel)
theorem n01134 : Solved ⟨5,0x2212090503,7,0x1000101160001011000000000⟩ :=
  fork (s:=⟨5,0x2212090503,7,0x1000101160001011000000000⟩) (includeChild 36 n01135 (includeChild 40 n01136 (includeChild 48 n01137 (includeChild 65 n01138 (includeChild 66 n01139 (includeChild 68 n01140 (includeChild 72 n01145 (includeChild 80 n01146 (includeChild 96 n01147 (noneLeft _)))))))))) (by decide +kernel)
theorem n01149 : Solved ⟨6,0x282412090503,6,0x1000101160001000000000000⟩ :=
  smaller 0x354201 0x6453120 4 (by decide +kernel)
theorem n01151 : Solved ⟨7,0x41302412090503,5,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n01152 : Solved ⟨7,0x42302412090503,5,0x1000101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n01153 : Solved ⟨7,0x44302412090503,5,0x1000101000000000000000000⟩ :=
  smaller 0x6534201 0x6453120 6 (by decide +kernel)
theorem n01156 : Solved ⟨9,0x605048302412090503,3,0x0⟩ :=
  smaller 0x261403587 0x3210546 2 (by decide +kernel)
theorem n01155 : Solved ⟨8,0x5048302412090503,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x5048302412090503,4,0x1000000000000000000000000⟩) (includeChild 96 n01156 (noneLeft _)) (by decide +kernel)
theorem n01157 : Solved ⟨8,0x6048302412090503,4,0x0⟩ :=
  smaller 0x76534201 0x6453120 7 (by decide +kernel)
theorem n01154 : Solved ⟨7,0x48302412090503,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x48302412090503,5,0x1000100000000000000000000⟩) (includeChild 80 n01155 (includeChild 96 n01157 (noneLeft _))) (by decide +kernel)
theorem n01159 : Solved ⟨8,0x6050302412090503,4,0x0⟩ :=
  smaller 0x21403576 0x3210546 2 (by decide +kernel)
theorem n01158 : Solved ⟨7,0x50302412090503,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x50302412090503,5,0x1000000000000000000000000⟩) (includeChild 96 n01159 (noneLeft _)) (by decide +kernel)
theorem n01160 : Solved ⟨7,0x60302412090503,5,0x0⟩ :=
  smaller 0x6534201 0x6453120 6 (by decide +kernel)
theorem n01150 : Solved ⟨6,0x302412090503,6,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x302412090503,6,0x1000101160000000000000000⟩) (includeChild 65 n01151 (includeChild 66 n01152 (includeChild 68 n01153 (includeChild 72 n01154 (includeChild 80 n01158 (includeChild 96 n01160 (noneLeft _))))))) (by decide +kernel)
theorem n01161 : Solved ⟨6,0x412412090503,6,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n01162 : Solved ⟨6,0x422412090503,6,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n01163 : Solved ⟨6,0x442412090503,6,0x1000101000000000000000000⟩ :=
  smaller 0x534201 0x6453120 5 (by decide +kernel)
theorem n01165 : Solved ⟨7,0x50482412090503,5,0x1000000000000000000000000⟩ :=
  smaller 0x4653120 0x5642310 5 (by decide +kernel)
theorem n01166 : Solved ⟨7,0x60482412090503,5,0x0⟩ :=
  smaller 0x6534201 0x6453120 6 (by decide +kernel)
theorem n01164 : Solved ⟨6,0x482412090503,6,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x482412090503,6,0x1000100000000000000000000⟩) (includeChild 80 n01165 (includeChild 96 n01166 (noneLeft _))) (by decide +kernel)
theorem n01168 : Solved ⟨7,0x60502412090503,5,0x0⟩ :=
  fork (s:=⟨7,0x60502412090503,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01167 : Solved ⟨6,0x502412090503,6,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x502412090503,6,0x1000000000000000000000000⟩) (includeChild 96 n01168 (noneLeft _)) (by decide +kernel)
theorem n01169 : Solved ⟨6,0x602412090503,6,0x0⟩ :=
  smaller 0x534201 0x6453120 5 (by decide +kernel)
theorem n01148 : Solved ⟨5,0x2412090503,7,0x1000101160001010000000000⟩ :=
  fork (s:=⟨5,0x2412090503,7,0x1000101160001010000000000⟩) (includeChild 40 n01149 (includeChild 48 n01150 (includeChild 65 n01161 (includeChild 66 n01162 (includeChild 68 n01163 (includeChild 72 n01164 (includeChild 80 n01167 (includeChild 96 n01169 (noneLeft _))))))))) (by decide +kernel)
theorem n01170 : Solved ⟨5,0x2812090503,7,0x1000101160001000000000000⟩ :=
  smaller 0x43120 0x6542310 4 (by decide +kernel)
theorem n01172 : Solved ⟨6,0x413012090503,6,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n01173 : Solved ⟨6,0x423012090503,6,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n01174 : Solved ⟨6,0x443012090503,6,0x1000101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n01175 : Solved ⟨6,0x483012090503,6,0x1000100000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n01177 : Solved ⟨7,0x60503012090503,5,0x0⟩ :=
  smaller 0x2103465 0x3210546 2 (by decide +kernel)
theorem n01176 : Solved ⟨6,0x503012090503,6,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x503012090503,6,0x1000000000000000000000000⟩) (includeChild 96 n01177 (noneLeft _)) (by decide +kernel)
theorem n01178 : Solved ⟨6,0x603012090503,6,0x0⟩ :=
  fork (s:=⟨6,0x603012090503,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01171 : Solved ⟨5,0x3012090503,7,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x3012090503,7,0x1000101160000000000000000⟩) (includeChild 65 n01172 (includeChild 66 n01173 (includeChild 68 n01174 (includeChild 72 n01175 (includeChild 80 n01176 (includeChild 96 n01178 (noneLeft _))))))) (by decide +kernel)
theorem n01179 : Solved ⟨5,0x4112090503,7,0x1000101140000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01180 : Solved ⟨5,0x4212090503,7,0x1000101100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01181 : Solved ⟨5,0x4412090503,7,0x1000101000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01182 : Solved ⟨5,0x4812090503,7,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01183 : Solved ⟨5,0x5012090503,7,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01184 : Solved ⟨5,0x6012090503,7,0x0⟩ :=
  fork (s:=⟨5,0x6012090503,7,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01028 : Solved ⟨4,0x12090503,8,0x1000101160001011601100000⟩ :=
  fork (s:=⟨4,0x12090503,8,0x1000101160001011601100000⟩) (includeChild 20 n01029 (includeChild 24 n01132 (includeChild 33 n01133 (includeChild 34 n01134 (includeChild 36 n01148 (includeChild 40 n01170 (includeChild 48 n01171 (includeChild 65 n01179 (includeChild 66 n01180 (includeChild 68 n01181 (includeChild 72 n01182 (includeChild 80 n01183 (includeChild 96 n01184 (noneLeft _)))))))))))))) (by decide +kernel)
theorem n01185 : Solved ⟨4,0x14090503,8,0x1000101160001011601000000⟩ :=
  smaller 0x3201 0x6543120 3 (by decide +kernel)
theorem n01186 : Solved ⟨4,0x18090503,8,0x1000101160001011600000000⟩ :=
  smaller 0x3120 0x6542310 3 (by decide +kernel)
theorem n01187 : Solved ⟨4,0x21090503,8,0x1000101160001011400000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n01188 : Solved ⟨4,0x22090503,8,0x1000101160001011000000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n01189 : Solved ⟨4,0x24090503,8,0x1000101160001010000000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n01190 : Solved ⟨4,0x28090503,8,0x1000101160001000000000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n01192 : Solved ⟨5,0x4130090503,7,0x1000101140000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n01193 : Solved ⟨5,0x4230090503,7,0x1000101100000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n01194 : Solved ⟨5,0x4430090503,7,0x1000101000000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n01195 : Solved ⟨5,0x4830090503,7,0x1000100000000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n01197 : Solved ⟨6,0x605030090503,6,0x0⟩ :=
  smaller 0x210354 0x3210546 2 (by decide +kernel)
theorem n01196 : Solved ⟨5,0x5030090503,7,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x5030090503,7,0x1000000000000000000000000⟩) (includeChild 96 n01197 (noneLeft _)) (by decide +kernel)
theorem n01198 : Solved ⟨5,0x6030090503,7,0x0⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n01191 : Solved ⟨4,0x30090503,8,0x1000101160000000000000000⟩ :=
  fork (s:=⟨4,0x30090503,8,0x1000101160000000000000000⟩) (includeChild 65 n01192 (includeChild 66 n01193 (includeChild 68 n01194 (includeChild 72 n01195 (includeChild 80 n01196 (includeChild 96 n01198 (noneLeft _))))))) (by decide +kernel)
theorem n01199 : Solved ⟨4,0x41090503,8,0x1000101140000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n01200 : Solved ⟨4,0x42090503,8,0x1000101100000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n01201 : Solved ⟨4,0x44090503,8,0x1000101000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n01202 : Solved ⟨4,0x48090503,8,0x1000100000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n01203 : Solved ⟨4,0x50090503,8,0x1000000000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n01204 : Solved ⟨4,0x60090503,8,0x0⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n00940 : Solved ⟨3,0x90503,9,0x1000101160001011601161400⟩ :=
  fork (s:=⟨3,0x90503,9,0x1000101160001011601161400⟩) (includeChild 10 n00941 (includeChild 12 n00942 (includeChild 17 n00943 (includeChild 18 n01028 (includeChild 20 n01185 (includeChild 24 n01186 (includeChild 33 n01187 (includeChild 34 n01188 (includeChild 36 n01189 (includeChild 40 n01190 (includeChild 48 n01191 (includeChild 65 n01199 (includeChild 66 n01200 (includeChild 68 n01201 (includeChild 72 n01202 (includeChild 80 n01203 (includeChild 96 n01204 (noneLeft _)))))))))))))))))) (by decide +kernel)
theorem n01207 : Solved ⟨5,0x110c0a0503,7,0x1000101160001011601140000⟩ :=
  smaller 0x32410 0x6534210 2 (by decide +kernel)
theorem n01208 : Solved ⟨5,0x120c0a0503,7,0x1000101160001011601100000⟩ :=
  smaller 0x43120 0x6542301 4 (by decide +kernel)
theorem n01209 : Solved ⟨5,0x140c0a0503,7,0x1000101160001011601000000⟩ :=
  smaller 0x42301 0x6543120 4 (by decide +kernel)
theorem n01210 : Solved ⟨5,0x180c0a0503,7,0x1000101160001011600000000⟩ :=
  smaller 0x43120 0x6542301 4 (by decide +kernel)
theorem n01211 : Solved ⟨5,0x210c0a0503,7,0x1000101160001011400000000⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n01212 : Solved ⟨5,0x220c0a0503,7,0x1000101160001011000000000⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n01213 : Solved ⟨5,0x240c0a0503,7,0x1000101160001010000000000⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n01214 : Solved ⟨5,0x280c0a0503,7,0x1000101160001000000000000⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n01216 : Solved ⟨6,0x41300c0a0503,6,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n01217 : Solved ⟨6,0x42300c0a0503,6,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n01218 : Solved ⟨6,0x44300c0a0503,6,0x1000101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n01219 : Solved ⟨6,0x48300c0a0503,6,0x1000100000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n01221 : Solved ⟨7,0x6050300c0a0503,5,0x0⟩ :=
  smaller 0x3210465 0x3210546 2 (by decide +kernel)
theorem n01220 : Solved ⟨6,0x50300c0a0503,6,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50300c0a0503,6,0x1000000000000000000000000⟩) (includeChild 96 n01221 (noneLeft _)) (by decide +kernel)
theorem n01222 : Solved ⟨6,0x60300c0a0503,6,0x0⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n01215 : Solved ⟨5,0x300c0a0503,7,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x300c0a0503,7,0x1000101160000000000000000⟩) (includeChild 65 n01216 (includeChild 66 n01217 (includeChild 68 n01218 (includeChild 72 n01219 (includeChild 80 n01220 (includeChild 96 n01222 (noneLeft _))))))) (by decide +kernel)
theorem n01223 : Solved ⟨5,0x410c0a0503,7,0x1000101140000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01224 : Solved ⟨5,0x420c0a0503,7,0x1000101100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01225 : Solved ⟨5,0x440c0a0503,7,0x1000101000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01226 : Solved ⟨5,0x480c0a0503,7,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01227 : Solved ⟨5,0x500c0a0503,7,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01228 : Solved ⟨5,0x600c0a0503,7,0x0⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n01206 : Solved ⟨4,0xc0a0503,8,0x1000101160001011601160000⟩ :=
  fork (s:=⟨4,0xc0a0503,8,0x1000101160001011601160000⟩) (includeChild 17 n01207 (includeChild 18 n01208 (includeChild 20 n01209 (includeChild 24 n01210 (includeChild 33 n01211 (includeChild 34 n01212 (includeChild 36 n01213 (includeChild 40 n01214 (includeChild 48 n01215 (includeChild 65 n01223 (includeChild 66 n01224 (includeChild 68 n01225 (includeChild 72 n01226 (includeChild 80 n01227 (includeChild 96 n01228 (noneLeft _)))))))))))))))) (by decide +kernel)
theorem n01229 : Solved ⟨4,0x110a0503,8,0x1000101160001011601140000⟩ :=
  smaller 0x2310 0x6534210 2 (by decide +kernel)
theorem n01230 : Solved ⟨4,0x120a0503,8,0x1000101160001011601100000⟩ :=
  smaller 0x3120 0x6542301 3 (by decide +kernel)
theorem n01233 : Solved ⟨6,0x2118140a0503,6,0x1000101160001011400000000⟩ :=
  smaller 0x435210 0x6453210 3 (by decide +kernel)
theorem n01234 : Solved ⟨6,0x2218140a0503,6,0x1000101160001011000000000⟩ :=
  smaller 0x435210 0x6453210 3 (by decide +kernel)
theorem n01235 : Solved ⟨6,0x2418140a0503,6,0x1000101160001010000000000⟩ :=
  smaller 0x542301 0x6534120 5 (by decide +kernel)
theorem n01236 : Solved ⟨6,0x2818140a0503,6,0x1000101160001000000000000⟩ :=
  smaller 0x534120 0x6542301 5 (by decide +kernel)
theorem n01237 : Solved ⟨6,0x3018140a0503,6,0x1000101160000000000000000⟩ :=
  smaller 0x542301 0x6534120 5 (by decide +kernel)
theorem n01238 : Solved ⟨6,0x4118140a0503,6,0x1000101140000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n01239 : Solved ⟨6,0x4218140a0503,6,0x1000101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n01240 : Solved ⟨6,0x4418140a0503,6,0x1000101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n01241 : Solved ⟨6,0x4818140a0503,6,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n01242 : Solved ⟨6,0x5018140a0503,6,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n01243 : Solved ⟨6,0x6018140a0503,6,0x0⟩ :=
  fork (s:=⟨6,0x6018140a0503,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01232 : Solved ⟨5,0x18140a0503,7,0x1000101160001011600000000⟩ :=
  fork (s:=⟨5,0x18140a0503,7,0x1000101160001011600000000⟩) (includeChild 33 n01233 (includeChild 34 n01234 (includeChild 36 n01235 (includeChild 40 n01236 (includeChild 48 n01237 (includeChild 65 n01238 (includeChild 66 n01239 (includeChild 68 n01240 (includeChild 72 n01241 (includeChild 80 n01242 (includeChild 96 n01243 (noneLeft _)))))))))))) (by decide +kernel)
theorem n01244 : Solved ⟨5,0x21140a0503,7,0x1000101160001011400000000⟩ :=
  smaller 0x34210 0x6453210 3 (by decide +kernel)
theorem n01245 : Solved ⟨5,0x22140a0503,7,0x1000101160001011000000000⟩ :=
  smaller 0x34210 0x6453210 3 (by decide +kernel)
theorem n01246 : Solved ⟨5,0x24140a0503,7,0x1000101160001010000000000⟩ :=
  smaller 0x42301 0x6534120 4 (by decide +kernel)
theorem n01249 : Solved ⟨7,0x413028140a0503,5,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n01250 : Solved ⟨7,0x423028140a0503,5,0x1000101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n01251 : Solved ⟨7,0x443028140a0503,5,0x1000101000000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n01252 : Solved ⟨7,0x483028140a0503,5,0x1000100000000000000000000⟩ :=
  smaller 0x6534120 0x6452301 6 (by decide +kernel)
theorem n01253 : Solved ⟨7,0x503028140a0503,5,0x1000000000000000000000000⟩ :=
  smaller 0x6452301 0x6534120 6 (by decide +kernel)
theorem n01254 : Solved ⟨7,0x603028140a0503,5,0x0⟩ :=
  smaller 0x6534120 0x6452301 6 (by decide +kernel)
theorem n01248 : Solved ⟨6,0x3028140a0503,6,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x3028140a0503,6,0x1000101160000000000000000⟩) (includeChild 65 n01249 (includeChild 66 n01250 (includeChild 68 n01251 (includeChild 72 n01252 (includeChild 80 n01253 (includeChild 96 n01254 (noneLeft _))))))) (by decide +kernel)
theorem n01255 : Solved ⟨6,0x4128140a0503,6,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n01256 : Solved ⟨6,0x4228140a0503,6,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n01257 : Solved ⟨6,0x4428140a0503,6,0x1000101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n01258 : Solved ⟨6,0x4828140a0503,6,0x1000100000000000000000000⟩ :=
  smaller 0x534120 0x6452301 5 (by decide +kernel)
theorem n01260 : Solved ⟨7,0x605028140a0503,5,0x0⟩ :=
  fork (s:=⟨7,0x605028140a0503,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01259 : Solved ⟨6,0x5028140a0503,6,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5028140a0503,6,0x1000000000000000000000000⟩) (includeChild 96 n01260 (noneLeft _)) (by decide +kernel)
theorem n01261 : Solved ⟨6,0x6028140a0503,6,0x0⟩ :=
  smaller 0x534120 0x6452301 5 (by decide +kernel)
theorem n01247 : Solved ⟨5,0x28140a0503,7,0x1000101160001000000000000⟩ :=
  fork (s:=⟨5,0x28140a0503,7,0x1000101160001000000000000⟩) (includeChild 48 n01248 (includeChild 65 n01255 (includeChild 66 n01256 (includeChild 68 n01257 (includeChild 72 n01258 (includeChild 80 n01259 (includeChild 96 n01261 (noneLeft _)))))))) (by decide +kernel)
theorem n01262 : Solved ⟨5,0x30140a0503,7,0x1000101160000000000000000⟩ :=
  smaller 0x42301 0x6534120 4 (by decide +kernel)
theorem n01263 : Solved ⟨5,0x41140a0503,7,0x1000101140000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01264 : Solved ⟨5,0x42140a0503,7,0x1000101100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01265 : Solved ⟨5,0x44140a0503,7,0x1000101000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01266 : Solved ⟨5,0x48140a0503,7,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01267 : Solved ⟨5,0x50140a0503,7,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n01268 : Solved ⟨5,0x60140a0503,7,0x0⟩ :=
  fork (s:=⟨5,0x60140a0503,7,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01231 : Solved ⟨4,0x140a0503,8,0x1000101160001011601000000⟩ :=
  fork (s:=⟨4,0x140a0503,8,0x1000101160001011601000000⟩) (includeChild 24 n01232 (includeChild 33 n01244 (includeChild 34 n01245 (includeChild 36 n01246 (includeChild 40 n01247 (includeChild 48 n01262 (includeChild 65 n01263 (includeChild 66 n01264 (includeChild 68 n01265 (includeChild 72 n01266 (includeChild 80 n01267 (includeChild 96 n01268 (noneLeft _))))))))))))) (by decide +kernel)
theorem n01269 : Solved ⟨4,0x180a0503,8,0x1000101160001011600000000⟩ :=
  smaller 0x3120 0x6542301 3 (by decide +kernel)
theorem n01270 : Solved ⟨4,0x210a0503,8,0x1000101160001011400000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n01271 : Solved ⟨4,0x220a0503,8,0x1000101160001011000000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n01272 : Solved ⟨4,0x240a0503,8,0x1000101160001010000000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n01273 : Solved ⟨4,0x280a0503,8,0x1000101160001000000000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n01275 : Solved ⟨5,0x41300a0503,7,0x1000101140000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n01276 : Solved ⟨5,0x42300a0503,7,0x1000101100000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n01277 : Solved ⟨5,0x44300a0503,7,0x1000101000000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n01278 : Solved ⟨5,0x48300a0503,7,0x1000100000000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n01280 : Solved ⟨6,0x6050300a0503,6,0x0⟩ :=
  smaller 0x210354 0x3210546 2 (by decide +kernel)
theorem n01279 : Solved ⟨5,0x50300a0503,7,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x50300a0503,7,0x1000000000000000000000000⟩) (includeChild 96 n01280 (noneLeft _)) (by decide +kernel)
theorem n01281 : Solved ⟨5,0x60300a0503,7,0x0⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n01274 : Solved ⟨4,0x300a0503,8,0x1000101160000000000000000⟩ :=
  fork (s:=⟨4,0x300a0503,8,0x1000101160000000000000000⟩) (includeChild 65 n01275 (includeChild 66 n01276 (includeChild 68 n01277 (includeChild 72 n01278 (includeChild 80 n01279 (includeChild 96 n01281 (noneLeft _))))))) (by decide +kernel)
theorem n01282 : Solved ⟨4,0x410a0503,8,0x1000101140000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n01283 : Solved ⟨4,0x420a0503,8,0x1000101100000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n01284 : Solved ⟨4,0x440a0503,8,0x1000101000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n01285 : Solved ⟨4,0x480a0503,8,0x1000100000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n01286 : Solved ⟨4,0x500a0503,8,0x1000000000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n01287 : Solved ⟨4,0x600a0503,8,0x0⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n01205 : Solved ⟨3,0xa0503,9,0x1000101160001011601161000⟩ :=
  fork (s:=⟨3,0xa0503,9,0x1000101160001011601161000⟩) (includeChild 12 n01206 (includeChild 17 n01229 (includeChild 18 n01230 (includeChild 20 n01231 (includeChild 24 n01269 (includeChild 33 n01270 (includeChild 34 n01271 (includeChild 36 n01272 (includeChild 40 n01273 (includeChild 48 n01274 (includeChild 65 n01282 (includeChild 66 n01283 (includeChild 68 n01284 (includeChild 72 n01285 (includeChild 80 n01286 (includeChild 96 n01287 (noneLeft _))))))))))))))))) (by decide +kernel)
theorem n01288 : Solved ⟨3,0xc0503,9,0x1000101160001011601160000⟩ :=
  smaller 0x201 0x6543120 2 (by decide +kernel)
theorem n01289 : Solved ⟨3,0x110503,9,0x1000101160001011601140000⟩ :=
  smaller 0x210 0x6534210 2 (by decide +kernel)
theorem n01290 : Solved ⟨3,0x120503,9,0x1000101160001011601100000⟩ :=
  smaller 0x210 0x6534210 2 (by decide +kernel)
theorem n01291 : Solved ⟨3,0x140503,9,0x1000101160001011601000000⟩ :=
  smaller 0x210 0x6534210 2 (by decide +kernel)
theorem n01293 : Solved ⟨4,0x21180503,8,0x1000101160001011400000000⟩ :=
  smaller 0x2310 0x6453210 2 (by decide +kernel)
theorem n01294 : Solved ⟨4,0x22180503,8,0x1000101160001011000000000⟩ :=
  smaller 0x2310 0x6453210 2 (by decide +kernel)
theorem n01295 : Solved ⟨4,0x24180503,8,0x1000101160001010000000000⟩ :=
  smaller 0x2310 0x6453210 2 (by decide +kernel)
theorem n01297 : Solved ⟨5,0x3028180503,7,0x1000101160000000000000000⟩ :=
  smaller 0x10432 0x6210543 2 (by decide +kernel)
theorem n01298 : Solved ⟨5,0x4128180503,7,0x1000101140000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n01299 : Solved ⟨5,0x4228180503,7,0x1000101100000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n01300 : Solved ⟨5,0x4428180503,7,0x1000101000000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n01301 : Solved ⟨5,0x4828180503,7,0x1000100000000000000000000⟩ :=
  smaller 0x41032 0x6210543 4 (by decide +kernel)
theorem n01302 : Solved ⟨5,0x5028180503,7,0x1000000000000000000000000⟩ :=
  smaller 0x41032 0x6210543 4 (by decide +kernel)
theorem n01303 : Solved ⟨5,0x6028180503,7,0x0⟩ :=
  smaller 0x42310 0x6453210 4 (by decide +kernel)
theorem n01296 : Solved ⟨4,0x28180503,8,0x1000101160001000000000000⟩ :=
  fork (s:=⟨4,0x28180503,8,0x1000101160001000000000000⟩) (includeChild 48 n01297 (includeChild 65 n01298 (includeChild 66 n01299 (includeChild 68 n01300 (includeChild 72 n01301 (includeChild 80 n01302 (includeChild 96 n01303 (noneLeft _)))))))) (by decide +kernel)
theorem n01304 : Solved ⟨4,0x30180503,8,0x1000101160000000000000000⟩ :=
  smaller 0x3210 0x6534210 3 (by decide +kernel)
theorem n01305 : Solved ⟨4,0x41180503,8,0x1000101140000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n01306 : Solved ⟨4,0x42180503,8,0x1000101100000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n01307 : Solved ⟨4,0x44180503,8,0x1000101000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n01308 : Solved ⟨4,0x48180503,8,0x1000100000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n01309 : Solved ⟨4,0x50180503,8,0x1000000000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n01310 : Solved ⟨4,0x60180503,8,0x0⟩ :=
  fork (s:=⟨4,0x60180503,8,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01292 : Solved ⟨3,0x180503,9,0x1000101160001011600000000⟩ :=
  fork (s:=⟨3,0x180503,9,0x1000101160001011600000000⟩) (includeChild 33 n01293 (includeChild 34 n01294 (includeChild 36 n01295 (includeChild 40 n01296 (includeChild 48 n01304 (includeChild 65 n01305 (includeChild 66 n01306 (includeChild 68 n01307 (includeChild 72 n01308 (includeChild 80 n01309 (includeChild 96 n01310 (noneLeft _)))))))))))) (by decide +kernel)
theorem n01311 : Solved ⟨3,0x210503,9,0x1000101160001011400000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n01312 : Solved ⟨3,0x220503,9,0x1000101160001011000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n01313 : Solved ⟨3,0x240503,9,0x1000101160001010000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n01314 : Solved ⟨3,0x280503,9,0x1000101160001000000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n01315 : Solved ⟨3,0x300503,9,0x1000101160000000000000000⟩ :=
  smaller 0x210 0x6534210 2 (by decide +kernel)
theorem n01316 : Solved ⟨3,0x410503,9,0x1000101140000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n01317 : Solved ⟨3,0x420503,9,0x1000101100000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n01318 : Solved ⟨3,0x440503,9,0x1000101000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n01319 : Solved ⟨3,0x480503,9,0x1000100000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n01320 : Solved ⟨3,0x500503,9,0x1000000000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n01321 : Solved ⟨3,0x600503,9,0x0⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n01322 : Solved ⟨2,0x603,10,0x1000101160001011601161600⟩ :=
  smaller 0x10 0x6543201 1 (by decide +kernel)
theorem n01323 : Solved ⟨2,0x903,10,0x1000101160001011601161400⟩ :=
  smaller 0x10 0x6542310 1 (by decide +kernel)
theorem n01324 : Solved ⟨2,0xa03,10,0x1000101160001011601161000⟩ :=
  smaller 0x10 0x6542310 1 (by decide +kernel)
theorem n01326 : Solved ⟨3,0x110c03,9,0x1000101160001011601140000⟩ :=
  smaller 0x120 0x6534210 1 (by decide +kernel)
theorem n01327 : Solved ⟨3,0x120c03,9,0x1000101160001011601100000⟩ :=
  smaller 0x120 0x6534210 1 (by decide +kernel)
theorem n01328 : Solved ⟨3,0x140c03,9,0x1000101160001011601000000⟩ :=
  smaller 0x201 0x6541032 2 (by decide +kernel)
theorem n01329 : Solved ⟨3,0x180c03,9,0x1000101160001011600000000⟩ :=
  smaller 0x210 0x6542310 2 (by decide +kernel)
theorem n01330 : Solved ⟨3,0x210c03,9,0x1000101160001011400000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n01331 : Solved ⟨3,0x220c03,9,0x1000101160001011000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n01332 : Solved ⟨3,0x240c03,9,0x1000101160001010000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n01333 : Solved ⟨3,0x280c03,9,0x1000101160001000000000000⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n01335 : Solved ⟨4,0x41300c03,8,0x1000101140000000000000000⟩ :=
  smaller 0x2310 0x5643210 2 (by decide +kernel)
theorem n01336 : Solved ⟨4,0x42300c03,8,0x1000101100000000000000000⟩ :=
  smaller 0x2310 0x5643210 2 (by decide +kernel)
theorem n01337 : Solved ⟨4,0x44300c03,8,0x1000101000000000000000000⟩ :=
  smaller 0x2310 0x5643210 2 (by decide +kernel)
theorem n01338 : Solved ⟨4,0x48300c03,8,0x1000100000000000000000000⟩ :=
  smaller 0x2310 0x5643210 2 (by decide +kernel)
theorem n01339 : Solved ⟨4,0x50300c03,8,0x1000000000000000000000000⟩ :=
  smaller 0x3120 0x6325410 3 (by decide +kernel)
theorem n01340 : Solved ⟨4,0x60300c03,8,0x0⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n01334 : Solved ⟨3,0x300c03,9,0x1000101160000000000000000⟩ :=
  fork (s:=⟨3,0x300c03,9,0x1000101160000000000000000⟩) (includeChild 65 n01335 (includeChild 66 n01336 (includeChild 68 n01337 (includeChild 72 n01338 (includeChild 80 n01339 (includeChild 96 n01340 (noneLeft _))))))) (by decide +kernel)
theorem n01341 : Solved ⟨3,0x410c03,9,0x1000101140000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n01342 : Solved ⟨3,0x420c03,9,0x1000101100000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n01343 : Solved ⟨3,0x440c03,9,0x1000101000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n01344 : Solved ⟨3,0x480c03,9,0x1000100000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n01345 : Solved ⟨3,0x500c03,9,0x1000000000000000000000000⟩ :=
  smaller 0x210 0x5643210 2 (by decide +kernel)
theorem n01346 : Solved ⟨3,0x600c03,9,0x0⟩ :=
  smaller 0x210 0x6453210 2 (by decide +kernel)
theorem n01325 : Solved ⟨2,0xc03,10,0x1000101160001011601160000⟩ :=
  fork (s:=⟨2,0xc03,10,0x1000101160001011601160000⟩) (includeChild 17 n01326 (includeChild 18 n01327 (includeChild 20 n01328 (includeChild 24 n01329 (includeChild 33 n01330 (includeChild 34 n01331 (includeChild 36 n01332 (includeChild 40 n01333 (includeChild 48 n01334 (includeChild 65 n01341 (includeChild 66 n01342 (includeChild 68 n01343 (includeChild 72 n01344 (includeChild 80 n01345 (includeChild 96 n01346 (noneLeft _)))))))))))))))) (by decide +kernel)
theorem n01347 : Solved ⟨2,0x1103,10,0x1000101160001011601140000⟩ :=
  smaller 0x10 0x6534210 1 (by decide +kernel)
theorem n01348 : Solved ⟨2,0x1203,10,0x1000101160001011601100000⟩ :=
  smaller 0x10 0x6534210 1 (by decide +kernel)
theorem n01349 : Solved ⟨2,0x1403,10,0x1000101160001011601000000⟩ :=
  smaller 0x10 0x6534210 1 (by decide +kernel)
theorem n01350 : Solved ⟨2,0x1803,10,0x1000101160001011600000000⟩ :=
  smaller 0x10 0x6542310 1 (by decide +kernel)
theorem n01351 : Solved ⟨2,0x2103,10,0x1000101160001011400000000⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n01352 : Solved ⟨2,0x2203,10,0x1000101160001011000000000⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n01353 : Solved ⟨2,0x2403,10,0x1000101160001010000000000⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n01354 : Solved ⟨2,0x2803,10,0x1000101160001000000000000⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n01355 : Solved ⟨2,0x3003,10,0x1000101160000000000000000⟩ :=
  smaller 0x10 0x6534210 1 (by decide +kernel)
theorem n01356 : Solved ⟨2,0x4103,10,0x1000101140000000000000000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n01357 : Solved ⟨2,0x4203,10,0x1000101100000000000000000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n01358 : Solved ⟨2,0x4403,10,0x1000101000000000000000000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n01359 : Solved ⟨2,0x4803,10,0x1000100000000000000000000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n01360 : Solved ⟨2,0x5003,10,0x1000000000000000000000000⟩ :=
  smaller 0x10 0x5643210 1 (by decide +kernel)
theorem n01361 : Solved ⟨2,0x6003,10,0x0⟩ :=
  smaller 0x10 0x6453210 1 (by decide +kernel)
theorem n01362 : Solved ⟨1,0x5,11,0x1000101160001011601161640⟩ :=
  smaller 0x0 0x6543120 0 (by decide +kernel)
theorem n01363 : Solved ⟨1,0x6,11,0x1000101160001011601161600⟩ :=
  smaller 0x0 0x6543201 0 (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n01374 : Solved ⟨11,0x242221181412110c0a0907,0,0x1000101160001010000000000⟩ :=
  identify 0 0xfedcba9876543210 0x6543210 (by decide +kernel)
theorem n01375 : Solved ⟨11,0x282221181412110c0a0907,0,0x1000101160001000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01376 : Solved ⟨11,0x302221181412110c0a0907,0,0x1000101160000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n01377 : Solved ⟨11,0x412221181412110c0a0907,0,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01378 : Solved ⟨11,0x422221181412110c0a0907,0,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n01379 : Solved ⟨11,0x442221181412110c0a0907,0,0x1000101000000000000000000⟩ :=
  identify 7 0xfedcba9875462130 0x6543102 (by decide +kernel)
theorem n01380 : Solved ⟨11,0x482221181412110c0a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01381 : Solved ⟨11,0x502221181412110c0a0907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n01382 : Solved ⟨11,0x602221181412110c0a0907,0,0x0⟩ :=
  identify 856 0xfedbca3698721540 0x6253410 (by decide +kernel)
theorem n01373 : Solved ⟨10,0x2221181412110c0a0907,1,0x1000101160001011000000000⟩ :=
  fork (s:=⟨10,0x2221181412110c0a0907,1,0x1000101160001011000000000⟩) (includeChild 36 n01374 (includeChild 40 n01375 (includeChild 48 n01376 (includeChild 65 n01377 (includeChild 66 n01378 (includeChild 68 n01379 (includeChild 72 n01380 (includeChild 80 n01381 (includeChild 96 n01382 (noneLeft _)))))))))) (by decide +kernel)
theorem n01383 : Solved ⟨10,0x2421181412110c0a0907,1,0x1000101160001010000000000⟩ :=
  smaller 0x9875642310 0x6543120 9 (by decide +kernel)
theorem n01384 : Solved ⟨10,0x2821181412110c0a0907,1,0x1000101160001000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01385 : Solved ⟨10,0x3021181412110c0a0907,1,0x1000101160000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n01386 : Solved ⟨10,0x4121181412110c0a0907,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01388 : Solved ⟨11,0x444221181412110c0a0907,0,0x1000101000000000000000000⟩ :=
  smaller 0x8a976453120 0x5643201 9 (by decide +kernel)
theorem n01389 : Solved ⟨11,0x484221181412110c0a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01390 : Solved ⟨11,0x504221181412110c0a0907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n01391 : Solved ⟨11,0x604221181412110c0a0907,0,0x0⟩ :=
  identify 948 0xdcfeba8936721540 0x5623410 (by decide +kernel)
theorem n01387 : Solved ⟨10,0x4221181412110c0a0907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨10,0x4221181412110c0a0907,1,0x1000101100000000000000000⟩) (includeChild 68 n01388 (includeChild 72 n01389 (includeChild 80 n01390 (includeChild 96 n01391 (noneLeft _))))) (by decide +kernel)
theorem n01392 : Solved ⟨10,0x4421181412110c0a0907,1,0x1000101000000000000000000⟩ :=
  smaller 0x9875642310 0x6543120 9 (by decide +kernel)
theorem n01393 : Solved ⟨10,0x4821181412110c0a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01394 : Solved ⟨10,0x5021181412110c0a0907,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n01395 : Solved ⟨10,0x6021181412110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6021181412110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01372 : Solved ⟨9,0x21181412110c0a0907,2,0x1000101160001011400000000⟩ :=
  fork (s:=⟨9,0x21181412110c0a0907,2,0x1000101160001011400000000⟩) (includeChild 34 n01373 (includeChild 36 n01383 (includeChild 40 n01384 (includeChild 48 n01385 (includeChild 65 n01386 (includeChild 66 n01387 (includeChild 68 n01392 (includeChild 72 n01393 (includeChild 80 n01394 (includeChild 96 n01395 (noneLeft _))))))))))) (by decide +kernel)
theorem n01396 : Solved ⟨9,0x22181412110c0a0907,2,0x1000101160001011000000000⟩ :=
  smaller 0x876453120 0x6543201 8 (by decide +kernel)
theorem n01397 : Solved ⟨9,0x24181412110c0a0907,2,0x1000101160001010000000000⟩ :=
  smaller 0x875642310 0x6543120 8 (by decide +kernel)
theorem n01398 : Solved ⟨9,0x28181412110c0a0907,2,0x1000101160001000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01399 : Solved ⟨9,0x30181412110c0a0907,2,0x1000101160000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n01400 : Solved ⟨9,0x41181412110c0a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x876543210 0x5643210 8 (by decide +kernel)
theorem n01401 : Solved ⟨9,0x42181412110c0a0907,2,0x1000101100000000000000000⟩ :=
  smaller 0x876543210 0x5643210 8 (by decide +kernel)
theorem n01402 : Solved ⟨9,0x44181412110c0a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x876543210 0x5643210 8 (by decide +kernel)
theorem n01403 : Solved ⟨9,0x48181412110c0a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01404 : Solved ⟨9,0x50181412110c0a0907,2,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n01405 : Solved ⟨9,0x60181412110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60181412110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01371 : Solved ⟨8,0x181412110c0a0907,3,0x1000101160001011600000000⟩ :=
  fork (s:=⟨8,0x181412110c0a0907,3,0x1000101160001011600000000⟩) (includeChild 33 n01372 (includeChild 34 n01396 (includeChild 36 n01397 (includeChild 40 n01398 (includeChild 48 n01399 (includeChild 65 n01400 (includeChild 66 n01401 (includeChild 68 n01402 (includeChild 72 n01403 (includeChild 80 n01404 (includeChild 96 n01405 (noneLeft _)))))))))))) (by decide +kernel)
theorem n01409 : Solved ⟨11,0x282422211412110c0a0907,0,0x1000101160001000000000000⟩ :=
  smaller 0x654a9873210 0x6453210 7 (by decide +kernel)
theorem n01410 : Solved ⟨11,0x302422211412110c0a0907,0,0x1000101160000000000000000⟩ :=
  smaller 0xa9873216540 0x6534210 10 (by decide +kernel)
theorem n01411 : Solved ⟨11,0x412422211412110c0a0907,0,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01412 : Solved ⟨11,0x422422211412110c0a0907,0,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n01413 : Solved ⟨11,0x442422211412110c0a0907,0,0x1000101000000000000000000⟩ :=
  overfull 2 (by decide +kernel)
theorem n01414 : Solved ⟨11,0x482422211412110c0a0907,0,0x1000100000000000000000000⟩ :=
  identify 15 0xfedcba9876543210 0x6542103 (by decide +kernel)
theorem n01415 : Solved ⟨11,0x502422211412110c0a0907,0,0x1000000000000000000000000⟩ :=
  smaller 0xa9873216540 0x6534210 10 (by decide +kernel)
theorem n01416 : Solved ⟨11,0x602422211412110c0a0907,0,0x0⟩ :=
  smaller 0xa6549873210 0x6453210 10 (by decide +kernel)
theorem n01408 : Solved ⟨10,0x2422211412110c0a0907,1,0x1000101160001010000000000⟩ :=
  fork (s:=⟨10,0x2422211412110c0a0907,1,0x1000101160001010000000000⟩) (includeChild 40 n01409 (includeChild 48 n01410 (includeChild 65 n01411 (includeChild 66 n01412 (includeChild 68 n01413 (includeChild 72 n01414 (includeChild 80 n01415 (includeChild 96 n01416 (noneLeft _))))))))) (by decide +kernel)
theorem n01418 : Solved ⟨11,0x302822211412110c0a0907,0,0x1000101160000000000000000⟩ :=
  identify 2 0xfedcb369a8721540 0x6253410 (by decide +kernel)
theorem n01419 : Solved ⟨11,0x412822211412110c0a0907,0,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01420 : Solved ⟨11,0x422822211412110c0a0907,0,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n01421 : Solved ⟨11,0x442822211412110c0a0907,0,0x1000101000000000000000000⟩ :=
  identify 8 0xfedbca5469872130 0x6453102 (by decide +kernel)
theorem n01422 : Solved ⟨11,0x482822211412110c0a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01423 : Solved ⟨11,0x502822211412110c0a0907,0,0x1000000000000000000000000⟩ :=
  identify 18 0xfedcba9873621540 0x6523104 (by decide +kernel)
theorem n01424 : Solved ⟨11,0x602822211412110c0a0907,0,0x0⟩ :=
  identify 31 0xfedcba6543219870 0x6423105 (by decide +kernel)
theorem n01417 : Solved ⟨10,0x2822211412110c0a0907,1,0x1000101160001000000000000⟩ :=
  fork (s:=⟨10,0x2822211412110c0a0907,1,0x1000101160001000000000000⟩) (includeChild 48 n01418 (includeChild 65 n01419 (includeChild 66 n01420 (includeChild 68 n01421 (includeChild 72 n01422 (includeChild 80 n01423 (includeChild 96 n01424 (noneLeft _)))))))) (by decide +kernel)
theorem n01425 : Solved ⟨10,0x3022211412110c0a0907,1,0x1000101160000000000000000⟩ :=
  smaller 0x9873216540 0x6534210 9 (by decide +kernel)
theorem n01426 : Solved ⟨10,0x4122211412110c0a0907,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01427 : Solved ⟨10,0x4222211412110c0a0907,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n01429 : Solved ⟨11,0x484422211412110c0a0907,0,0x1000100000000000000000000⟩ :=
  identify 72 0xdcfeb87a96543210 0x5643210 (by decide +kernel)
theorem n01430 : Solved ⟨11,0x504422211412110c0a0907,0,0x1000000000000000000000000⟩ :=
  smaller 0xa9873216540 0x6534210 10 (by decide +kernel)
theorem n01431 : Solved ⟨11,0x604422211412110c0a0907,0,0x0⟩ :=
  identify 539 0xfecbda9546213870 0x6435102 (by decide +kernel)
theorem n01428 : Solved ⟨10,0x4422211412110c0a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x4422211412110c0a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n01429 (includeChild 80 n01430 (includeChild 96 n01431 (noneLeft _)))) (by decide +kernel)
theorem n01433 : Solved ⟨11,0x504822211412110c0a0907,0,0x1000000000000000000000000⟩ :=
  identify 75 0xdcfeb879a3621540 0x5623410 (by decide +kernel)
theorem n01434 : Solved ⟨11,0x604822211412110c0a0907,0,0x0⟩ :=
  identify 557 0xfecbda9654387210 0x6425103 (by decide +kernel)
theorem n01432 : Solved ⟨10,0x4822211412110c0a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x4822211412110c0a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n01433 (includeChild 96 n01434 (noneLeft _))) (by decide +kernel)
theorem n01435 : Solved ⟨10,0x5022211412110c0a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x9873216540 0x6534210 9 (by decide +kernel)
theorem n01436 : Solved ⟨10,0x6022211412110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6022211412110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01407 : Solved ⟨9,0x22211412110c0a0907,2,0x1000101160001011000000000⟩ :=
  fork (s:=⟨9,0x22211412110c0a0907,2,0x1000101160001011000000000⟩) (includeChild 36 n01408 (includeChild 40 n01417 (includeChild 48 n01425 (includeChild 65 n01426 (includeChild 66 n01427 (includeChild 68 n01428 (includeChild 72 n01432 (includeChild 80 n01435 (includeChild 96 n01436 (noneLeft _)))))))))) (by decide +kernel)
theorem n01437 : Solved ⟨9,0x24211412110c0a0907,2,0x1000101160001010000000000⟩ :=
  smaller 0x875642310 0x6543120 8 (by decide +kernel)
theorem n01440 : Solved ⟨11,0x413028211412110c0a0907,0,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01441 : Solved ⟨11,0x423028211412110c0a0907,0,0x1000101100000000000000000⟩ :=
  identify 17 0xfedcba8973612450 0x6523401 (by decide +kernel)
theorem n01442 : Solved ⟨11,0x443028211412110c0a0907,0,0x1000101000000000000000000⟩ :=
  smaller 0xa9875642310 0x6543120 10 (by decide +kernel)
theorem n01443 : Solved ⟨11,0x483028211412110c0a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01444 : Solved ⟨11,0x503028211412110c0a0907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n01445 : Solved ⟨11,0x603028211412110c0a0907,0,0x0⟩ :=
  identify 40 0xfedcba3625184970 0x6213405 (by decide +kernel)
theorem n01439 : Solved ⟨10,0x3028211412110c0a0907,1,0x1000101160000000000000000⟩ :=
  fork (s:=⟨10,0x3028211412110c0a0907,1,0x1000101160000000000000000⟩) (includeChild 65 n01440 (includeChild 66 n01441 (includeChild 68 n01442 (includeChild 72 n01443 (includeChild 80 n01444 (includeChild 96 n01445 (noneLeft _))))))) (by decide +kernel)
theorem n01446 : Solved ⟨10,0x4128211412110c0a0907,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01448 : Solved ⟨11,0x444228211412110c0a0907,0,0x1000101000000000000000000⟩ :=
  smaller 0x87a96453120 0x5643201 8 (by decide +kernel)
theorem n01449 : Solved ⟨11,0x484228211412110c0a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01450 : Solved ⟨11,0x504228211412110c0a0907,0,0x1000000000000000000000000⟩ :=
  identify 76 0xdcfeb87a96354210 0x5624130 (by decide +kernel)
theorem n01451 : Solved ⟨11,0x604228211412110c0a0907,0,0x0⟩ :=
  identify 553 0xfecbda9645387120 0x6425301 (by decide +kernel)
theorem n01447 : Solved ⟨10,0x4228211412110c0a0907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨10,0x4228211412110c0a0907,1,0x1000101100000000000000000⟩) (includeChild 68 n01448 (includeChild 72 n01449 (includeChild 80 n01450 (includeChild 96 n01451 (noneLeft _))))) (by decide +kernel)
theorem n01452 : Solved ⟨10,0x4428211412110c0a0907,1,0x1000101000000000000000000⟩ :=
  smaller 0x9875642310 0x6543120 9 (by decide +kernel)
theorem n01453 : Solved ⟨10,0x4828211412110c0a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01455 : Solved ⟨11,0x605028211412110c0a0907,0,0x0⟩ :=
  identify 571 0xfecbda9362587140 0x6215304 (by decide +kernel)
theorem n01454 : Solved ⟨10,0x5028211412110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5028211412110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01455 (noneLeft _)) (by decide +kernel)
theorem n01456 : Solved ⟨10,0x6028211412110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6028211412110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01438 : Solved ⟨9,0x28211412110c0a0907,2,0x1000101160001000000000000⟩ :=
  fork (s:=⟨9,0x28211412110c0a0907,2,0x1000101160001000000000000⟩) (includeChild 48 n01439 (includeChild 65 n01446 (includeChild 66 n01447 (includeChild 68 n01452 (includeChild 72 n01453 (includeChild 80 n01454 (includeChild 96 n01456 (noneLeft _)))))))) (by decide +kernel)
theorem n01457 : Solved ⟨9,0x30211412110c0a0907,2,0x1000101160000000000000000⟩ :=
  smaller 0x873216540 0x6534210 8 (by decide +kernel)
theorem n01458 : Solved ⟨9,0x41211412110c0a0907,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01460 : Solved ⟨10,0x4442211412110c0a0907,1,0x1000101000000000000000000⟩ :=
  smaller 0x7986453120 0x5643201 8 (by decide +kernel)
theorem n01461 : Solved ⟨10,0x4842211412110c0a0907,1,0x1000100000000000000000000⟩ :=
  smaller 0x7986453120 0x5643201 8 (by decide +kernel)
theorem n01462 : Solved ⟨10,0x5042211412110c0a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x9873216540 0x6534210 9 (by decide +kernel)
theorem n01463 : Solved ⟨10,0x6042211412110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6042211412110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01459 : Solved ⟨9,0x42211412110c0a0907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42211412110c0a0907,2,0x1000101100000000000000000⟩) (includeChild 68 n01460 (includeChild 72 n01461 (includeChild 80 n01462 (includeChild 96 n01463 (noneLeft _))))) (by decide +kernel)
theorem n01464 : Solved ⟨9,0x44211412110c0a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x875642310 0x6543120 8 (by decide +kernel)
theorem n01467 : Solved ⟨11,0x605048211412110c0a0907,0,0x0⟩ :=
  identify 564 0xedcbfa7635298410 0x5216430 (by decide +kernel)
theorem n01466 : Solved ⟨10,0x5048211412110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5048211412110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01467 (noneLeft _)) (by decide +kernel)
theorem n01468 : Solved ⟨10,0x6048211412110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6048211412110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01465 : Solved ⟨9,0x48211412110c0a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48211412110c0a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n01466 (includeChild 96 n01468 (noneLeft _))) (by decide +kernel)
theorem n01469 : Solved ⟨9,0x50211412110c0a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x873216540 0x6534210 8 (by decide +kernel)
theorem n01470 : Solved ⟨9,0x60211412110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60211412110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01406 : Solved ⟨8,0x211412110c0a0907,3,0x1000101160001011400000000⟩ :=
  fork (s:=⟨8,0x211412110c0a0907,3,0x1000101160001011400000000⟩) (includeChild 34 n01407 (includeChild 36 n01437 (includeChild 40 n01438 (includeChild 48 n01457 (includeChild 65 n01458 (includeChild 66 n01459 (includeChild 68 n01464 (includeChild 72 n01465 (includeChild 80 n01469 (includeChild 96 n01470 (noneLeft _))))))))))) (by decide +kernel)
theorem n01471 : Solved ⟨8,0x221412110c0a0907,3,0x1000101160001011000000000⟩ :=
  smaller 0x76453120 0x6543201 7 (by decide +kernel)
theorem n01472 : Solved ⟨8,0x241412110c0a0907,3,0x1000101160001010000000000⟩ :=
  smaller 0x75642310 0x6543120 7 (by decide +kernel)
theorem n01475 : Solved ⟨10,0x4130281412110c0a0907,1,0x1000101140000000000000000⟩ :=
  smaller 0x8796543210 0x5643210 7 (by decide +kernel)
theorem n01476 : Solved ⟨10,0x4230281412110c0a0907,1,0x1000101100000000000000000⟩ :=
  smaller 0x8796543210 0x5643210 7 (by decide +kernel)
theorem n01477 : Solved ⟨10,0x4430281412110c0a0907,1,0x1000101000000000000000000⟩ :=
  smaller 0x8796543210 0x5643210 7 (by decide +kernel)
theorem n01478 : Solved ⟨10,0x4830281412110c0a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01479 : Solved ⟨10,0x5030281412110c0a0907,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n01480 : Solved ⟨10,0x6030281412110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6030281412110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01474 : Solved ⟨9,0x30281412110c0a0907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x30281412110c0a0907,2,0x1000101160000000000000000⟩) (includeChild 65 n01475 (includeChild 66 n01476 (includeChild 68 n01477 (includeChild 72 n01478 (includeChild 80 n01479 (includeChild 96 n01480 (noneLeft _))))))) (by decide +kernel)
theorem n01481 : Solved ⟨9,0x41281412110c0a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n01482 : Solved ⟨9,0x42281412110c0a0907,2,0x1000101100000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n01483 : Solved ⟨9,0x44281412110c0a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n01484 : Solved ⟨9,0x48281412110c0a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01486 : Solved ⟨10,0x6050281412110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050281412110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01485 : Solved ⟨9,0x50281412110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50281412110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01486 (noneLeft _)) (by decide +kernel)
theorem n01487 : Solved ⟨9,0x60281412110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60281412110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01473 : Solved ⟨8,0x281412110c0a0907,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨8,0x281412110c0a0907,3,0x1000101160001000000000000⟩) (includeChild 48 n01474 (includeChild 65 n01481 (includeChild 66 n01482 (includeChild 68 n01483 (includeChild 72 n01484 (includeChild 80 n01485 (includeChild 96 n01487 (noneLeft _)))))))) (by decide +kernel)
theorem n01488 : Solved ⟨8,0x301412110c0a0907,3,0x1000101160000000000000000⟩ :=
  smaller 0x73216540 0x6534210 7 (by decide +kernel)
theorem n01489 : Solved ⟨8,0x411412110c0a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n01490 : Solved ⟨8,0x421412110c0a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n01491 : Solved ⟨8,0x441412110c0a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n01492 : Solved ⟨8,0x481412110c0a0907,3,0x1000100000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n01493 : Solved ⟨8,0x501412110c0a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n01494 : Solved ⟨8,0x601412110c0a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x601412110c0a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01370 : Solved ⟨7,0x1412110c0a0907,4,0x1000101160001011601000000⟩ :=
  fork (s:=⟨7,0x1412110c0a0907,4,0x1000101160001011601000000⟩) (includeChild 24 n01371 (includeChild 33 n01406 (includeChild 34 n01471 (includeChild 36 n01472 (includeChild 40 n01473 (includeChild 48 n01488 (includeChild 65 n01489 (includeChild 66 n01490 (includeChild 68 n01491 (includeChild 72 n01492 (includeChild 80 n01493 (includeChild 96 n01494 (noneLeft _))))))))))))) (by decide +kernel)
theorem n01498 : Solved ⟨10,0x2422211812110c0a0907,1,0x1000101160001010000000000⟩ :=
  smaller 0x6549873210 0x6453210 6 (by decide +kernel)
theorem n01499 : Solved ⟨10,0x2822211812110c0a0907,1,0x1000101160001000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01501 : Solved ⟨11,0x413022211812110c0a0907,0,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01502 : Solved ⟨11,0x423022211812110c0a0907,0,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n01503 : Solved ⟨11,0x443022211812110c0a0907,0,0x1000101000000000000000000⟩ :=
  identify 855 0xfedcba9873621540 0x6523410 (by decide +kernel)
theorem n01504 : Solved ⟨11,0x483022211812110c0a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01505 : Solved ⟨11,0x503022211812110c0a0907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n01506 : Solved ⟨11,0x603022211812110c0a0907,0,0x0⟩ :=
  identify 25 0xfedcba3654921870 0x6243105 (by decide +kernel)
theorem n01500 : Solved ⟨10,0x3022211812110c0a0907,1,0x1000101160000000000000000⟩ :=
  fork (s:=⟨10,0x3022211812110c0a0907,1,0x1000101160000000000000000⟩) (includeChild 65 n01501 (includeChild 66 n01502 (includeChild 68 n01503 (includeChild 72 n01504 (includeChild 80 n01505 (includeChild 96 n01506 (noneLeft _))))))) (by decide +kernel)
theorem n01507 : Solved ⟨10,0x4122211812110c0a0907,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01508 : Solved ⟨10,0x4222211812110c0a0907,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n01510 : Solved ⟨11,0x484422211812110c0a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01511 : Solved ⟨11,0x504422211812110c0a0907,0,0x1000000000000000000000000⟩ :=
  identify 140 0xdcfeb879a3621540 0x5623410 (by decide +kernel)
theorem n01512 : Solved ⟨11,0x604422211812110c0a0907,0,0x0⟩ :=
  identify 863 0xfecdba9654873210 0x6452310 (by decide +kernel)
theorem n01509 : Solved ⟨10,0x4422211812110c0a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x4422211812110c0a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n01510 (includeChild 80 n01511 (includeChild 96 n01512 (noneLeft _)))) (by decide +kernel)
theorem n01513 : Solved ⟨10,0x4822211812110c0a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01515 : Solved ⟨11,0x605022211812110c0a0907,0,0x0⟩ :=
  identify 376 0xcbfed3a987654210 0x2654310 (by decide +kernel)
theorem n01514 : Solved ⟨10,0x5022211812110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5022211812110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01515 (noneLeft _)) (by decide +kernel)
theorem n01516 : Solved ⟨10,0x6022211812110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6022211812110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01497 : Solved ⟨9,0x22211812110c0a0907,2,0x1000101160001011000000000⟩ :=
  fork (s:=⟨9,0x22211812110c0a0907,2,0x1000101160001011000000000⟩) (includeChild 36 n01498 (includeChild 40 n01499 (includeChild 48 n01500 (includeChild 65 n01507 (includeChild 66 n01508 (includeChild 68 n01509 (includeChild 72 n01513 (includeChild 80 n01514 (includeChild 96 n01516 (noneLeft _)))))))))) (by decide +kernel)
theorem n01518 : Solved ⟨10,0x2824211812110c0a0907,1,0x1000101160001000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01520 : Solved ⟨11,0x413024211812110c0a0907,0,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01521 : Solved ⟨11,0x423024211812110c0a0907,0,0x1000101100000000000000000⟩ :=
  identify 30 0xfedcba8973612450 0x6523401 (by decide +kernel)
theorem n01522 : Solved ⟨11,0x443024211812110c0a0907,0,0x1000101000000000000000000⟩ :=
  identify 10 0xfedcba9782561340 0x6513402 (by decide +kernel)
theorem n01523 : Solved ⟨11,0x483024211812110c0a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01524 : Solved ⟨11,0x503024211812110c0a0907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n01525 : Solved ⟨11,0x603024211812110c0a0907,0,0x0⟩ :=
  identify 38 0xfedcba3852649170 0x6214305 (by decide +kernel)
theorem n01519 : Solved ⟨10,0x3024211812110c0a0907,1,0x1000101160000000000000000⟩ :=
  fork (s:=⟨10,0x3024211812110c0a0907,1,0x1000101160000000000000000⟩) (includeChild 65 n01520 (includeChild 66 n01521 (includeChild 68 n01522 (includeChild 72 n01523 (includeChild 80 n01524 (includeChild 96 n01525 (noneLeft _))))))) (by decide +kernel)
theorem n01526 : Solved ⟨10,0x4124211812110c0a0907,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01528 : Solved ⟨11,0x444224211812110c0a0907,0,0x1000101000000000000000000⟩ :=
  identify 47 0xdcfeb789a6542130 0x5643102 (by decide +kernel)
theorem n01529 : Solved ⟨11,0x484224211812110c0a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01530 : Solved ⟨11,0x504224211812110c0a0907,0,0x1000000000000000000000000⟩ :=
  identify 141 0xfedcba9873162450 0x6523041 (by decide +kernel)
theorem n01531 : Solved ⟨11,0x604224211812110c0a0907,0,0x0⟩ :=
  identify 543 0xfecbda9645837120 0x6425301 (by decide +kernel)
theorem n01527 : Solved ⟨10,0x4224211812110c0a0907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨10,0x4224211812110c0a0907,1,0x1000101100000000000000000⟩) (includeChild 68 n01528 (includeChild 72 n01529 (includeChild 80 n01530 (includeChild 96 n01531 (noneLeft _))))) (by decide +kernel)
theorem n01533 : Solved ⟨11,0x484424211812110c0a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01534 : Solved ⟨11,0x504424211812110c0a0907,0,0x1000000000000000000000000⟩ :=
  identify 49 0xdcfeb78a92561340 0x5613402 (by decide +kernel)
theorem n01535 : Solved ⟨11,0x604424211812110c0a0907,0,0x0⟩ :=
  identify 556 0xfecbda9564278130 0x6415302 (by decide +kernel)
theorem n01532 : Solved ⟨10,0x4424211812110c0a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x4424211812110c0a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n01533 (includeChild 80 n01534 (includeChild 96 n01535 (noneLeft _)))) (by decide +kernel)
theorem n01536 : Solved ⟨10,0x4824211812110c0a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01538 : Solved ⟨11,0x605024211812110c0a0907,0,0x0⟩ :=
  identify 572 0xfebcda9258371640 0x6125304 (by decide +kernel)
theorem n01537 : Solved ⟨10,0x5024211812110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5024211812110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01538 (noneLeft _)) (by decide +kernel)
theorem n01539 : Solved ⟨10,0x6024211812110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6024211812110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01517 : Solved ⟨9,0x24211812110c0a0907,2,0x1000101160001010000000000⟩ :=
  fork (s:=⟨9,0x24211812110c0a0907,2,0x1000101160001010000000000⟩) (includeChild 40 n01518 (includeChild 48 n01519 (includeChild 65 n01526 (includeChild 66 n01527 (includeChild 68 n01532 (includeChild 72 n01536 (includeChild 80 n01537 (includeChild 96 n01539 (noneLeft _))))))))) (by decide +kernel)
theorem n01540 : Solved ⟨9,0x28211812110c0a0907,2,0x1000101160001000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01542 : Solved ⟨10,0x4130211812110c0a0907,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01544 : Solved ⟨11,0x444230211812110c0a0907,0,0x1000101000000000000000000⟩ :=
  smaller 0x87a96453120 0x5643201 8 (by decide +kernel)
theorem n01545 : Solved ⟨11,0x484230211812110c0a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01546 : Solved ⟨11,0x504230211812110c0a0907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n01547 : Solved ⟨11,0x604230211812110c0a0907,0,0x0⟩ :=
  identify 375 0xcbfed3a987645120 0x2654301 (by decide +kernel)
theorem n01543 : Solved ⟨10,0x4230211812110c0a0907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨10,0x4230211812110c0a0907,1,0x1000101100000000000000000⟩) (includeChild 68 n01544 (includeChild 72 n01545 (includeChild 80 n01546 (includeChild 96 n01547 (noneLeft _))))) (by decide +kernel)
theorem n01549 : Solved ⟨11,0x484430211812110c0a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01550 : Solved ⟨11,0x504430211812110c0a0907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n01551 : Solved ⟨11,0x604430211812110c0a0907,0,0x0⟩ :=
  identify 865 0xfebdca9258736140 0x6152340 (by decide +kernel)
theorem n01548 : Solved ⟨10,0x4430211812110c0a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x4430211812110c0a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n01549 (includeChild 80 n01550 (includeChild 96 n01551 (noneLeft _)))) (by decide +kernel)
theorem n01552 : Solved ⟨10,0x4830211812110c0a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01553 : Solved ⟨10,0x5030211812110c0a0907,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n01554 : Solved ⟨10,0x6030211812110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6030211812110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01541 : Solved ⟨9,0x30211812110c0a0907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x30211812110c0a0907,2,0x1000101160000000000000000⟩) (includeChild 65 n01542 (includeChild 66 n01543 (includeChild 68 n01548 (includeChild 72 n01552 (includeChild 80 n01553 (includeChild 96 n01554 (noneLeft _))))))) (by decide +kernel)
theorem n01555 : Solved ⟨9,0x41211812110c0a0907,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01557 : Solved ⟨10,0x4442211812110c0a0907,1,0x1000101000000000000000000⟩ :=
  smaller 0x7986453120 0x5643201 8 (by decide +kernel)
theorem n01558 : Solved ⟨10,0x4842211812110c0a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01559 : Solved ⟨10,0x5042211812110c0a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x7986453120 0x5643201 8 (by decide +kernel)
theorem n01560 : Solved ⟨10,0x6042211812110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6042211812110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01556 : Solved ⟨9,0x42211812110c0a0907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42211812110c0a0907,2,0x1000101100000000000000000⟩) (includeChild 68 n01557 (includeChild 72 n01558 (includeChild 80 n01559 (includeChild 96 n01560 (noneLeft _))))) (by decide +kernel)
theorem n01562 : Solved ⟨10,0x4844211812110c0a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01564 : Solved ⟨11,0x605044211812110c0a0907,0,0x0⟩ :=
  identify 565 0xedbcfa7528396410 0x5126430 (by decide +kernel)
theorem n01563 : Solved ⟨10,0x5044211812110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5044211812110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01564 (noneLeft _)) (by decide +kernel)
theorem n01565 : Solved ⟨10,0x6044211812110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6044211812110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01561 : Solved ⟨9,0x44211812110c0a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44211812110c0a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n01562 (includeChild 80 n01563 (includeChild 96 n01565 (noneLeft _)))) (by decide +kernel)
theorem n01566 : Solved ⟨9,0x48211812110c0a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01568 : Solved ⟨10,0x6050211812110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050211812110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01567 : Solved ⟨9,0x50211812110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50211812110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01568 (noneLeft _)) (by decide +kernel)
theorem n01569 : Solved ⟨9,0x60211812110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60211812110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01496 : Solved ⟨8,0x211812110c0a0907,3,0x1000101160001011400000000⟩ :=
  fork (s:=⟨8,0x211812110c0a0907,3,0x1000101160001011400000000⟩) (includeChild 34 n01497 (includeChild 36 n01517 (includeChild 40 n01540 (includeChild 48 n01541 (includeChild 65 n01555 (includeChild 66 n01556 (includeChild 68 n01561 (includeChild 72 n01566 (includeChild 80 n01567 (includeChild 96 n01569 (noneLeft _))))))))))) (by decide +kernel)
theorem n01570 : Solved ⟨8,0x221812110c0a0907,3,0x1000101160001011000000000⟩ :=
  smaller 0x76453120 0x6543201 7 (by decide +kernel)
theorem n01572 : Solved ⟨9,0x28241812110c0a0907,2,0x1000101160001000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01574 : Solved ⟨10,0x4130241812110c0a0907,1,0x1000101140000000000000000⟩ :=
  smaller 0x8796543210 0x5643210 7 (by decide +kernel)
theorem n01575 : Solved ⟨10,0x4230241812110c0a0907,1,0x1000101100000000000000000⟩ :=
  smaller 0x8796543210 0x5643210 7 (by decide +kernel)
theorem n01577 : Solved ⟨11,0x484430241812110c0a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01578 : Solved ⟨11,0x504430241812110c0a0907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n01579 : Solved ⟨11,0x604430241812110c0a0907,0,0x0⟩ :=
  identify 563 0xfecbda9251487630 0x6105342 (by decide +kernel)
theorem n01576 : Solved ⟨10,0x4430241812110c0a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x4430241812110c0a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n01577 (includeChild 80 n01578 (includeChild 96 n01579 (noneLeft _)))) (by decide +kernel)
theorem n01580 : Solved ⟨10,0x4830241812110c0a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01581 : Solved ⟨10,0x5030241812110c0a0907,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n01582 : Solved ⟨10,0x6030241812110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6030241812110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01573 : Solved ⟨9,0x30241812110c0a0907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x30241812110c0a0907,2,0x1000101160000000000000000⟩) (includeChild 65 n01574 (includeChild 66 n01575 (includeChild 68 n01576 (includeChild 72 n01580 (includeChild 80 n01581 (includeChild 96 n01582 (noneLeft _))))))) (by decide +kernel)
theorem n01583 : Solved ⟨9,0x41241812110c0a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n01584 : Solved ⟨9,0x42241812110c0a0907,2,0x1000101100000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n01586 : Solved ⟨10,0x4844241812110c0a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01587 : Solved ⟨10,0x5044241812110c0a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x7986543210 0x5643210 8 (by decide +kernel)
theorem n01588 : Solved ⟨10,0x6044241812110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6044241812110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01585 : Solved ⟨9,0x44241812110c0a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44241812110c0a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n01586 (includeChild 80 n01587 (includeChild 96 n01588 (noneLeft _)))) (by decide +kernel)
theorem n01589 : Solved ⟨9,0x48241812110c0a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01591 : Solved ⟨10,0x6050241812110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050241812110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01590 : Solved ⟨9,0x50241812110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50241812110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01591 (noneLeft _)) (by decide +kernel)
theorem n01592 : Solved ⟨9,0x60241812110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60241812110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01571 : Solved ⟨8,0x241812110c0a0907,3,0x1000101160001010000000000⟩ :=
  fork (s:=⟨8,0x241812110c0a0907,3,0x1000101160001010000000000⟩) (includeChild 40 n01572 (includeChild 48 n01573 (includeChild 65 n01583 (includeChild 66 n01584 (includeChild 68 n01585 (includeChild 72 n01589 (includeChild 80 n01590 (includeChild 96 n01592 (noneLeft _))))))))) (by decide +kernel)
theorem n01593 : Solved ⟨8,0x281812110c0a0907,3,0x1000101160001000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01595 : Solved ⟨9,0x41301812110c0a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n01596 : Solved ⟨9,0x42301812110c0a0907,2,0x1000101100000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n01597 : Solved ⟨9,0x44301812110c0a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x786543210 0x5643210 7 (by decide +kernel)
theorem n01598 : Solved ⟨9,0x48301812110c0a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01599 : Solved ⟨9,0x50301812110c0a0907,2,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n01600 : Solved ⟨9,0x60301812110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60301812110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01594 : Solved ⟨8,0x301812110c0a0907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x301812110c0a0907,3,0x1000101160000000000000000⟩) (includeChild 65 n01595 (includeChild 66 n01596 (includeChild 68 n01597 (includeChild 72 n01598 (includeChild 80 n01599 (includeChild 96 n01600 (noneLeft _))))))) (by decide +kernel)
theorem n01601 : Solved ⟨8,0x411812110c0a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n01602 : Solved ⟨8,0x421812110c0a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n01603 : Solved ⟨8,0x441812110c0a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n01604 : Solved ⟨8,0x481812110c0a0907,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01605 : Solved ⟨8,0x501812110c0a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x76543210 0x5643210 7 (by decide +kernel)
theorem n01606 : Solved ⟨8,0x601812110c0a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x601812110c0a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01495 : Solved ⟨7,0x1812110c0a0907,4,0x1000101160001011600000000⟩ :=
  fork (s:=⟨7,0x1812110c0a0907,4,0x1000101160001011600000000⟩) (includeChild 33 n01496 (includeChild 34 n01570 (includeChild 36 n01571 (includeChild 40 n01593 (includeChild 48 n01594 (includeChild 65 n01601 (includeChild 66 n01602 (includeChild 68 n01603 (includeChild 72 n01604 (includeChild 80 n01605 (includeChild 96 n01606 (noneLeft _)))))))))))) (by decide +kernel)
theorem n01609 : Solved ⟨9,0x24222112110c0a0907,2,0x1000101160001010000000000⟩ :=
  smaller 0x548763210 0x6453210 6 (by decide +kernel)
theorem n01610 : Solved ⟨9,0x28222112110c0a0907,2,0x1000101160001000000000000⟩ :=
  smaller 0x548763210 0x6453210 6 (by decide +kernel)
theorem n01612 : Solved ⟨10,0x4130222112110c0a0907,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01613 : Solved ⟨10,0x4230222112110c0a0907,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n01615 : Solved ⟨11,0x484430222112110c0a0907,0,0x1000100000000000000000000⟩ :=
  identify 555 0xfedcb9a876543210 0x6542103 (by decide +kernel)
theorem n01616 : Solved ⟨11,0x504430222112110c0a0907,0,0x1000000000000000000000000⟩ :=
  identify 542 0xfedcb9a768321540 0x6532104 (by decide +kernel)
theorem n01617 : Solved ⟨11,0x604430222112110c0a0907,0,0x0⟩ :=
  smaller 0xa9854763210 0x6453210 10 (by decide +kernel)
theorem n01614 : Solved ⟨10,0x4430222112110c0a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x4430222112110c0a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n01615 (includeChild 80 n01616 (includeChild 96 n01617 (noneLeft _)))) (by decide +kernel)
theorem n01619 : Solved ⟨11,0x504830222112110c0a0907,0,0x1000000000000000000000000⟩ :=
  identify 131 0xfecbda9376852410 0x6251043 (by decide +kernel)
theorem n01620 : Solved ⟨11,0x604830222112110c0a0907,0,0x0⟩ :=
  smaller 0xa9854763210 0x6453210 10 (by decide +kernel)
theorem n01618 : Solved ⟨10,0x4830222112110c0a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x4830222112110c0a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n01619 (includeChild 96 n01620 (noneLeft _))) (by decide +kernel)
theorem n01622 : Solved ⟨11,0x605030222112110c0a0907,0,0x0⟩ :=
  identify 158 0xfecbd9a321574680 0x6231045 (by decide +kernel)
theorem n01621 : Solved ⟨10,0x5030222112110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5030222112110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01622 (noneLeft _)) (by decide +kernel)
theorem n01623 : Solved ⟨10,0x6030222112110c0a0907,1,0x0⟩ :=
  smaller 0x9854763210 0x6453210 9 (by decide +kernel)
theorem n01611 : Solved ⟨9,0x30222112110c0a0907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x30222112110c0a0907,2,0x1000101160000000000000000⟩) (includeChild 65 n01612 (includeChild 66 n01613 (includeChild 68 n01614 (includeChild 72 n01618 (includeChild 80 n01621 (includeChild 96 n01623 (noneLeft _))))))) (by decide +kernel)
theorem n01624 : Solved ⟨9,0x41222112110c0a0907,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01625 : Solved ⟨9,0x42222112110c0a0907,2,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n01628 : Solved ⟨11,0x504844222112110c0a0907,0,0x1000000000000000000000000⟩ :=
  identify 69 0xedcbf76a54839210 0x5426310 (by decide +kernel)
theorem n01629 : Solved ⟨11,0x604844222112110c0a0907,0,0x0⟩ :=
  smaller 0xa9854763210 0x6453210 10 (by decide +kernel)
theorem n01627 : Solved ⟨10,0x4844222112110c0a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x4844222112110c0a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n01628 (includeChild 96 n01629 (noneLeft _))) (by decide +kernel)
theorem n01631 : Solved ⟨11,0x605044222112110c0a0907,0,0x0⟩ :=
  identify 274 0xedcbfa7695432180 0x5432610 (by decide +kernel)
theorem n01630 : Solved ⟨10,0x5044222112110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5044222112110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01631 (noneLeft _)) (by decide +kernel)
theorem n01632 : Solved ⟨10,0x6044222112110c0a0907,1,0x0⟩ :=
  smaller 0x9854763210 0x6453210 9 (by decide +kernel)
theorem n01626 : Solved ⟨9,0x44222112110c0a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44222112110c0a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n01627 (includeChild 80 n01630 (includeChild 96 n01632 (noneLeft _)))) (by decide +kernel)
theorem n01635 : Solved ⟨11,0x605048222112110c0a0907,0,0x0⟩ :=
  identify 344 0xcbedf3a769548210 0x2546310 (by decide +kernel)
theorem n01634 : Solved ⟨10,0x5048222112110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5048222112110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01635 (noneLeft _)) (by decide +kernel)
theorem n01636 : Solved ⟨10,0x6048222112110c0a0907,1,0x0⟩ :=
  smaller 0x9854763210 0x6453210 9 (by decide +kernel)
theorem n01633 : Solved ⟨9,0x48222112110c0a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48222112110c0a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n01634 (includeChild 96 n01636 (noneLeft _))) (by decide +kernel)
theorem n01638 : Solved ⟨10,0x6050222112110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050222112110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01637 : Solved ⟨9,0x50222112110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50222112110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01638 (noneLeft _)) (by decide +kernel)
theorem n01639 : Solved ⟨9,0x60222112110c0a0907,2,0x0⟩ :=
  smaller 0x854763210 0x6453210 8 (by decide +kernel)
theorem n01608 : Solved ⟨8,0x222112110c0a0907,3,0x1000101160001011000000000⟩ :=
  fork (s:=⟨8,0x222112110c0a0907,3,0x1000101160001011000000000⟩) (includeChild 36 n01609 (includeChild 40 n01610 (includeChild 48 n01611 (includeChild 65 n01624 (includeChild 66 n01625 (includeChild 68 n01626 (includeChild 72 n01633 (includeChild 80 n01637 (includeChild 96 n01639 (noneLeft _)))))))))) (by decide +kernel)
theorem n01641 : Solved ⟨9,0x28242112110c0a0907,2,0x1000101160001000000000000⟩ :=
  smaller 0x548762310 0x6453120 6 (by decide +kernel)
theorem n01643 : Solved ⟨10,0x4130242112110c0a0907,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01645 : Solved ⟨11,0x444230242112110c0a0907,0,0x1000101000000000000000000⟩ :=
  identify 52 0xfebdc9a123867450 0x6354012 (by decide +kernel)
theorem n01646 : Solved ⟨11,0x484230242112110c0a0907,0,0x1000100000000000000000000⟩ :=
  identify 88 0xfecbda9845736120 0x6425031 (by decide +kernel)
theorem n01647 : Solved ⟨11,0x504230242112110c0a0907,0,0x1000000000000000000000000⟩ :=
  identify 85 0xfecdba9312768450 0x6352041 (by decide +kernel)
theorem n01648 : Solved ⟨11,0x604230242112110c0a0907,0,0x0⟩ :=
  identify 55 0xfedcba9485312760 0x6432051 (by decide +kernel)
theorem n01644 : Solved ⟨10,0x4230242112110c0a0907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨10,0x4230242112110c0a0907,1,0x1000101100000000000000000⟩) (includeChild 68 n01645 (includeChild 72 n01646 (includeChild 80 n01647 (includeChild 96 n01648 (noneLeft _))))) (by decide +kernel)
theorem n01649 : Solved ⟨10,0x4430242112110c0a0907,1,0x1000101000000000000000000⟩ :=
  smaller 0x9854762310 0x6453120 9 (by decide +kernel)
theorem n01651 : Solved ⟨11,0x504830242112110c0a0907,0,0x1000000000000000000000000⟩ :=
  identify 93 0xfedbc9a768253140 0x6512034 (by decide +kernel)
theorem n01652 : Solved ⟨11,0x604830242112110c0a0907,0,0x0⟩ :=
  smaller 0xa9854762310 0x6453120 10 (by decide +kernel)
theorem n01650 : Solved ⟨10,0x4830242112110c0a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x4830242112110c0a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n01651 (includeChild 96 n01652 (noneLeft _))) (by decide +kernel)
theorem n01654 : Solved ⟨11,0x605030242112110c0a0907,0,0x0⟩ :=
  identify 148 0xfedcb9a321754680 0x6321045 (by decide +kernel)
theorem n01653 : Solved ⟨10,0x5030242112110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5030242112110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01654 (noneLeft _)) (by decide +kernel)
theorem n01655 : Solved ⟨10,0x6030242112110c0a0907,1,0x0⟩ :=
  smaller 0x9854762310 0x6453120 9 (by decide +kernel)
theorem n01642 : Solved ⟨9,0x30242112110c0a0907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x30242112110c0a0907,2,0x1000101160000000000000000⟩) (includeChild 65 n01643 (includeChild 66 n01644 (includeChild 68 n01649 (includeChild 72 n01650 (includeChild 80 n01653 (includeChild 96 n01655 (noneLeft _))))))) (by decide +kernel)
theorem n01656 : Solved ⟨9,0x41242112110c0a0907,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01659 : Solved ⟨11,0x484442242112110c0a0907,0,0x1000100000000000000000000⟩ :=
  smaller 0x76a98453120 0x5643201 8 (by decide +kernel)
theorem n01660 : Solved ⟨11,0x504442242112110c0a0907,0,0x1000000000000000000000000⟩ :=
  smaller 0x76a98453120 0x5643201 8 (by decide +kernel)
theorem n01661 : Solved ⟨11,0x604442242112110c0a0907,0,0x0⟩ :=
  smaller 0xa8954762310 0x6453120 10 (by decide +kernel)
theorem n01658 : Solved ⟨10,0x4442242112110c0a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x4442242112110c0a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n01659 (includeChild 80 n01660 (includeChild 96 n01661 (noneLeft _)))) (by decide +kernel)
theorem n01663 : Solved ⟨11,0x504842242112110c0a0907,0,0x1000000000000000000000000⟩ :=
  identify 552 0xedcfb76a54983210 0x5462310 (by decide +kernel)
theorem n01664 : Solved ⟨11,0x604842242112110c0a0907,0,0x0⟩ :=
  identify 86 0xdcfbe45a98736120 0x4625301 (by decide +kernel)
theorem n01662 : Solved ⟨10,0x4842242112110c0a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x4842242112110c0a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n01663 (includeChild 96 n01664 (noneLeft _))) (by decide +kernel)
theorem n01666 : Solved ⟨11,0x605042242112110c0a0907,0,0x0⟩ :=
  identify 279 0xcdefb321954a7680 0x3456210 (by decide +kernel)
theorem n01665 : Solved ⟨10,0x5042242112110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5042242112110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01666 (noneLeft _)) (by decide +kernel)
theorem n01667 : Solved ⟨10,0x6042242112110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6042242112110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01657 : Solved ⟨9,0x42242112110c0a0907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42242112110c0a0907,2,0x1000101100000000000000000⟩) (includeChild 68 n01658 (includeChild 72 n01662 (includeChild 80 n01665 (includeChild 96 n01667 (noneLeft _))))) (by decide +kernel)
theorem n01668 : Solved ⟨9,0x44242112110c0a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x854762310 0x6453120 8 (by decide +kernel)
theorem n01671 : Solved ⟨11,0x605048242112110c0a0907,0,0x0⟩ :=
  identify 603 0xdecbf5947a632810 0x4521630 (by decide +kernel)
theorem n01670 : Solved ⟨10,0x5048242112110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5048242112110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01671 (noneLeft _)) (by decide +kernel)
theorem n01672 : Solved ⟨10,0x6048242112110c0a0907,1,0x0⟩ :=
  smaller 0x9854762310 0x6453120 9 (by decide +kernel)
theorem n01669 : Solved ⟨9,0x48242112110c0a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48242112110c0a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n01670 (includeChild 96 n01672 (noneLeft _))) (by decide +kernel)
theorem n01674 : Solved ⟨10,0x6050242112110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050242112110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01673 : Solved ⟨9,0x50242112110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50242112110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01674 (noneLeft _)) (by decide +kernel)
theorem n01675 : Solved ⟨9,0x60242112110c0a0907,2,0x0⟩ :=
  smaller 0x854762310 0x6453120 8 (by decide +kernel)
theorem n01640 : Solved ⟨8,0x242112110c0a0907,3,0x1000101160001010000000000⟩ :=
  fork (s:=⟨8,0x242112110c0a0907,3,0x1000101160001010000000000⟩) (includeChild 40 n01641 (includeChild 48 n01642 (includeChild 65 n01656 (includeChild 66 n01657 (includeChild 68 n01668 (includeChild 72 n01669 (includeChild 80 n01673 (includeChild 96 n01675 (noneLeft _))))))))) (by decide +kernel)
theorem n01678 : Solved ⟨10,0x4130282112110c0a0907,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01680 : Solved ⟨11,0x444230282112110c0a0907,0,0x1000101000000000000000000⟩ :=
  smaller 0x876a9453120 0x5643201 7 (by decide +kernel)
theorem n01681 : Solved ⟨11,0x484230282112110c0a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01682 : Solved ⟨11,0x504230282112110c0a0907,0,0x1000000000000000000000000⟩ :=
  identify 100 0xfecbda9376812450 0x6253041 (by decide +kernel)
theorem n01683 : Solved ⟨11,0x604230282112110c0a0907,0,0x0⟩ :=
  identify 97 0xfecbda9348517260 0x6243051 (by decide +kernel)
theorem n01679 : Solved ⟨10,0x4230282112110c0a0907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨10,0x4230282112110c0a0907,1,0x1000101100000000000000000⟩) (includeChild 68 n01680 (includeChild 72 n01681 (includeChild 80 n01682 (includeChild 96 n01683 (noneLeft _))))) (by decide +kernel)
theorem n01685 : Solved ⟨11,0x484430282112110c0a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01686 : Solved ⟨11,0x504430282112110c0a0907,0,0x1000000000000000000000000⟩ :=
  identify 545 0xfedbc9a768253140 0x6512304 (by decide +kernel)
theorem n01687 : Solved ⟨11,0x604430282112110c0a0907,0,0x0⟩ :=
  identify 554 0xfedbc9a548231760 0x6412305 (by decide +kernel)
theorem n01684 : Solved ⟨10,0x4430282112110c0a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x4430282112110c0a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n01685 (includeChild 80 n01686 (includeChild 96 n01687 (noneLeft _)))) (by decide +kernel)
theorem n01688 : Solved ⟨10,0x4830282112110c0a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01690 : Solved ⟨11,0x605030282112110c0a0907,0,0x0⟩ :=
  identify 177 0xfedcba9325176480 0x6213054 (by decide +kernel)
theorem n01689 : Solved ⟨10,0x5030282112110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5030282112110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01690 (noneLeft _)) (by decide +kernel)
theorem n01691 : Solved ⟨10,0x6030282112110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6030282112110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01677 : Solved ⟨9,0x30282112110c0a0907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x30282112110c0a0907,2,0x1000101160000000000000000⟩) (includeChild 65 n01678 (includeChild 66 n01679 (includeChild 68 n01684 (includeChild 72 n01688 (includeChild 80 n01689 (includeChild 96 n01691 (noneLeft _))))))) (by decide +kernel)
theorem n01692 : Solved ⟨9,0x41282112110c0a0907,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01694 : Solved ⟨10,0x4442282112110c0a0907,1,0x1000101000000000000000000⟩ :=
  smaller 0x7698453120 0x5643201 7 (by decide +kernel)
theorem n01695 : Solved ⟨10,0x4842282112110c0a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01697 : Solved ⟨11,0x605042282112110c0a0907,0,0x0⟩ :=
  identify 346 0xcbdef3954a768210 0x2456310 (by decide +kernel)
theorem n01696 : Solved ⟨10,0x5042282112110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5042282112110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01697 (noneLeft _)) (by decide +kernel)
theorem n01698 : Solved ⟨10,0x6042282112110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6042282112110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01693 : Solved ⟨9,0x42282112110c0a0907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42282112110c0a0907,2,0x1000101100000000000000000⟩) (includeChild 68 n01694 (includeChild 72 n01695 (includeChild 80 n01696 (includeChild 96 n01698 (noneLeft _))))) (by decide +kernel)
theorem n01700 : Solved ⟨10,0x4844282112110c0a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01702 : Solved ⟨11,0x605044282112110c0a0907,0,0x0⟩ :=
  identify 290 0xedcbfa7659483210 0x5421630 (by decide +kernel)
theorem n01701 : Solved ⟨10,0x5044282112110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5044282112110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01702 (noneLeft _)) (by decide +kernel)
theorem n01703 : Solved ⟨10,0x6044282112110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6044282112110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01699 : Solved ⟨9,0x44282112110c0a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44282112110c0a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n01700 (includeChild 80 n01701 (includeChild 96 n01703 (noneLeft _)))) (by decide +kernel)
theorem n01704 : Solved ⟨9,0x48282112110c0a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01706 : Solved ⟨10,0x6050282112110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050282112110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01705 : Solved ⟨9,0x50282112110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50282112110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01706 (noneLeft _)) (by decide +kernel)
theorem n01707 : Solved ⟨9,0x60282112110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60282112110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01676 : Solved ⟨8,0x282112110c0a0907,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨8,0x282112110c0a0907,3,0x1000101160001000000000000⟩) (includeChild 48 n01677 (includeChild 65 n01692 (includeChild 66 n01693 (includeChild 68 n01699 (includeChild 72 n01704 (includeChild 80 n01705 (includeChild 96 n01707 (noneLeft _)))))))) (by decide +kernel)
theorem n01709 : Solved ⟨9,0x41302112110c0a0907,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01711 : Solved ⟨10,0x4442302112110c0a0907,1,0x1000101000000000000000000⟩ :=
  smaller 0x7698453120 0x5643201 7 (by decide +kernel)
theorem n01712 : Solved ⟨10,0x4842302112110c0a0907,1,0x1000100000000000000000000⟩ :=
  smaller 0x7698453120 0x5643201 7 (by decide +kernel)
theorem n01714 : Solved ⟨11,0x605042302112110c0a0907,0,0x0⟩ :=
  identify 591 0xcbefd3a769821540 0x2563410 (by decide +kernel)
theorem n01713 : Solved ⟨10,0x5042302112110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5042302112110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01714 (noneLeft _)) (by decide +kernel)
theorem n01715 : Solved ⟨10,0x6042302112110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6042302112110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01710 : Solved ⟨9,0x42302112110c0a0907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42302112110c0a0907,2,0x1000101100000000000000000⟩) (includeChild 68 n01711 (includeChild 72 n01712 (includeChild 80 n01713 (includeChild 96 n01715 (noneLeft _))))) (by decide +kernel)
theorem n01718 : Solved ⟨11,0x504844302112110c0a0907,0,0x1000000000000000000000000⟩ :=
  identify 92 0xedfbc6789a253140 0x5612304 (by decide +kernel)
theorem n01719 : Solved ⟨11,0x604844302112110c0a0907,0,0x0⟩ :=
  identify 604 0xdfcbe5748a932610 0x4621530 (by decide +kernel)
theorem n01717 : Solved ⟨10,0x4844302112110c0a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x4844302112110c0a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n01718 (includeChild 96 n01719 (noneLeft _))) (by decide +kernel)
theorem n01721 : Solved ⟨11,0x605044302112110c0a0907,0,0x0⟩ :=
  identify 304 0xedbcfa7623158940 0x5312640 (by decide +kernel)
theorem n01720 : Solved ⟨10,0x5044302112110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5044302112110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01721 (noneLeft _)) (by decide +kernel)
theorem n01722 : Solved ⟨10,0x6044302112110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6044302112110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01716 : Solved ⟨9,0x44302112110c0a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44302112110c0a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n01717 (includeChild 80 n01720 (includeChild 96 n01722 (noneLeft _)))) (by decide +kernel)
theorem n01725 : Solved ⟨11,0x605048302112110c0a0907,0,0x0⟩ :=
  identify 724 0xdcefb3a769852410 0x2561430 (by decide +kernel)
theorem n01724 : Solved ⟨10,0x5048302112110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5048302112110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01725 (noneLeft _)) (by decide +kernel)
theorem n01726 : Solved ⟨10,0x6048302112110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6048302112110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01723 : Solved ⟨9,0x48302112110c0a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48302112110c0a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n01724 (includeChild 96 n01726 (noneLeft _))) (by decide +kernel)
theorem n01728 : Solved ⟨10,0x6050302112110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050302112110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01727 : Solved ⟨9,0x50302112110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50302112110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01728 (noneLeft _)) (by decide +kernel)
theorem n01729 : Solved ⟨9,0x60302112110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60302112110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01708 : Solved ⟨8,0x302112110c0a0907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x302112110c0a0907,3,0x1000101160000000000000000⟩) (includeChild 65 n01709 (includeChild 66 n01710 (includeChild 68 n01716 (includeChild 72 n01723 (includeChild 80 n01727 (includeChild 96 n01729 (noneLeft _))))))) (by decide +kernel)
theorem n01730 : Solved ⟨8,0x412112110c0a0907,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01732 : Solved ⟨9,0x44422112110c0a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x687453120 0x5643201 7 (by decide +kernel)
theorem n01733 : Solved ⟨9,0x48422112110c0a0907,2,0x1000100000000000000000000⟩ :=
  smaller 0x687453120 0x5643201 7 (by decide +kernel)
theorem n01734 : Solved ⟨9,0x50422112110c0a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x687453120 0x5643201 7 (by decide +kernel)
theorem n01735 : Solved ⟨9,0x60422112110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60422112110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01731 : Solved ⟨8,0x422112110c0a0907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x422112110c0a0907,3,0x1000101100000000000000000⟩) (includeChild 68 n01732 (includeChild 72 n01733 (includeChild 80 n01734 (includeChild 96 n01735 (noneLeft _))))) (by decide +kernel)
theorem n01739 : Solved ⟨11,0x605048442112110c0a0907,0,0x0⟩ :=
  identify 70 0xfedcba6594372810 0x5421360 (by decide +kernel)
theorem n01738 : Solved ⟨10,0x5048442112110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5048442112110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01739 (noneLeft _)) (by decide +kernel)
theorem n01740 : Solved ⟨10,0x6048442112110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6048442112110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01737 : Solved ⟨9,0x48442112110c0a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48442112110c0a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n01738 (includeChild 96 n01740 (noneLeft _))) (by decide +kernel)
theorem n01742 : Solved ⟨10,0x6050442112110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050442112110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01741 : Solved ⟨9,0x50442112110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50442112110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01742 (noneLeft _)) (by decide +kernel)
theorem n01743 : Solved ⟨9,0x60442112110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60442112110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01736 : Solved ⟨8,0x442112110c0a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x442112110c0a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n01737 (includeChild 80 n01741 (includeChild 96 n01743 (noneLeft _)))) (by decide +kernel)
theorem n01746 : Solved ⟨10,0x6050482112110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050482112110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01745 : Solved ⟨9,0x50482112110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50482112110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01746 (noneLeft _)) (by decide +kernel)
theorem n01747 : Solved ⟨9,0x60482112110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60482112110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01744 : Solved ⟨8,0x482112110c0a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x482112110c0a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n01745 (includeChild 96 n01747 (noneLeft _))) (by decide +kernel)
theorem n01749 : Solved ⟨9,0x60502112110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60502112110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01748 : Solved ⟨8,0x502112110c0a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x502112110c0a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n01749 (noneLeft _)) (by decide +kernel)
theorem n01750 : Solved ⟨8,0x602112110c0a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x602112110c0a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01607 : Solved ⟨7,0x2112110c0a0907,4,0x1000101160001011400000000⟩ :=
  fork (s:=⟨7,0x2112110c0a0907,4,0x1000101160001011400000000⟩) (includeChild 34 n01608 (includeChild 36 n01640 (includeChild 40 n01676 (includeChild 48 n01708 (includeChild 65 n01730 (includeChild 66 n01731 (includeChild 68 n01736 (includeChild 72 n01744 (includeChild 80 n01748 (includeChild 96 n01750 (noneLeft _))))))))))) (by decide +kernel)
theorem n01751 : Solved ⟨7,0x2212110c0a0907,4,0x1000101160001011000000000⟩ :=
  smaller 0x6453120 0x6543201 6 (by decide +kernel)
theorem n01755 : Solved ⟨10,0x4130282412110c0a0907,1,0x1000101140000000000000000⟩ :=
  smaller 0x8769543210 0x5643210 6 (by decide +kernel)
theorem n01756 : Solved ⟨10,0x4230282412110c0a0907,1,0x1000101100000000000000000⟩ :=
  smaller 0x8769543210 0x5643210 6 (by decide +kernel)
theorem n01758 : Solved ⟨11,0x484430282412110c0a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01759 : Solved ⟨11,0x504430282412110c0a0907,0,0x1000000000000000000000000⟩ :=
  identify 58 0xfedcba9786251430 0x6510342 (by decide +kernel)
theorem n01760 : Solved ⟨11,0x604430282412110c0a0907,0,0x0⟩ :=
  identify 145 0xfedcb9a548213760 0x6410325 (by decide +kernel)
theorem n01757 : Solved ⟨10,0x4430282412110c0a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x4430282412110c0a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n01758 (includeChild 80 n01759 (includeChild 96 n01760 (noneLeft _)))) (by decide +kernel)
theorem n01761 : Solved ⟨10,0x4830282412110c0a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01763 : Solved ⟨11,0x605030282412110c0a0907,0,0x0⟩ :=
  identify 185 0xfecbda9251436780 0x6102354 (by decide +kernel)
theorem n01762 : Solved ⟨10,0x5030282412110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5030282412110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01763 (noneLeft _)) (by decide +kernel)
theorem n01764 : Solved ⟨10,0x6030282412110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6030282412110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01754 : Solved ⟨9,0x30282412110c0a0907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x30282412110c0a0907,2,0x1000101160000000000000000⟩) (includeChild 65 n01755 (includeChild 66 n01756 (includeChild 68 n01757 (includeChild 72 n01761 (includeChild 80 n01762 (includeChild 96 n01764 (noneLeft _))))))) (by decide +kernel)
theorem n01765 : Solved ⟨9,0x41282412110c0a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n01766 : Solved ⟨9,0x42282412110c0a0907,2,0x1000101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n01768 : Solved ⟨10,0x4844282412110c0a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01770 : Solved ⟨11,0x605044282412110c0a0907,0,0x0⟩ :=
  identify 319 0xedcbfa7654921830 0x5410632 (by decide +kernel)
theorem n01769 : Solved ⟨10,0x5044282412110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5044282412110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01770 (noneLeft _)) (by decide +kernel)
theorem n01771 : Solved ⟨10,0x6044282412110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6044282412110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01767 : Solved ⟨9,0x44282412110c0a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44282412110c0a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n01768 (includeChild 80 n01769 (includeChild 96 n01771 (noneLeft _)))) (by decide +kernel)
theorem n01772 : Solved ⟨9,0x48282412110c0a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01774 : Solved ⟨10,0x6050282412110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050282412110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01773 : Solved ⟨9,0x50282412110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50282412110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01774 (noneLeft _)) (by decide +kernel)
theorem n01775 : Solved ⟨9,0x60282412110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60282412110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01753 : Solved ⟨8,0x282412110c0a0907,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨8,0x282412110c0a0907,3,0x1000101160001000000000000⟩) (includeChild 48 n01754 (includeChild 65 n01765 (includeChild 66 n01766 (includeChild 68 n01767 (includeChild 72 n01772 (includeChild 80 n01773 (includeChild 96 n01775 (noneLeft _)))))))) (by decide +kernel)
theorem n01777 : Solved ⟨9,0x41302412110c0a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n01778 : Solved ⟨9,0x42302412110c0a0907,2,0x1000101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n01780 : Solved ⟨10,0x4844302412110c0a0907,1,0x1000100000000000000000000⟩ :=
  smaller 0x7698543210 0x5643210 7 (by decide +kernel)
theorem n01782 : Solved ⟨11,0x605044302412110c0a0907,0,0x0⟩ :=
  identify 303 0xfdcbea9821354760 0x6310542 (by decide +kernel)
theorem n01781 : Solved ⟨10,0x5044302412110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5044302412110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01782 (noneLeft _)) (by decide +kernel)
theorem n01783 : Solved ⟨10,0x6044302412110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6044302412110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01779 : Solved ⟨9,0x44302412110c0a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44302412110c0a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n01780 (includeChild 80 n01781 (includeChild 96 n01783 (noneLeft _)))) (by decide +kernel)
theorem n01786 : Solved ⟨11,0x605048302412110c0a0907,0,0x0⟩ :=
  identify 327 0xfcbdea9852416370 0x6102543 (by decide +kernel)
theorem n01785 : Solved ⟨10,0x5048302412110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5048302412110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01786 (noneLeft _)) (by decide +kernel)
theorem n01787 : Solved ⟨10,0x6048302412110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6048302412110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01784 : Solved ⟨9,0x48302412110c0a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x48302412110c0a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n01785 (includeChild 96 n01787 (noneLeft _))) (by decide +kernel)
theorem n01789 : Solved ⟨10,0x6050302412110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050302412110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01788 : Solved ⟨9,0x50302412110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50302412110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01789 (noneLeft _)) (by decide +kernel)
theorem n01790 : Solved ⟨9,0x60302412110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60302412110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01776 : Solved ⟨8,0x302412110c0a0907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x302412110c0a0907,3,0x1000101160000000000000000⟩) (includeChild 65 n01777 (includeChild 66 n01778 (includeChild 68 n01779 (includeChild 72 n01784 (includeChild 80 n01788 (includeChild 96 n01790 (noneLeft _))))))) (by decide +kernel)
theorem n01791 : Solved ⟨8,0x412412110c0a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n01792 : Solved ⟨8,0x422412110c0a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n01794 : Solved ⟨9,0x48442412110c0a0907,2,0x1000100000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n01795 : Solved ⟨9,0x50442412110c0a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n01796 : Solved ⟨9,0x60442412110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60442412110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01793 : Solved ⟨8,0x442412110c0a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x442412110c0a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n01794 (includeChild 80 n01795 (includeChild 96 n01796 (noneLeft _)))) (by decide +kernel)
theorem n01799 : Solved ⟨10,0x6050482412110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050482412110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01798 : Solved ⟨9,0x50482412110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50482412110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01799 (noneLeft _)) (by decide +kernel)
theorem n01800 : Solved ⟨9,0x60482412110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60482412110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01797 : Solved ⟨8,0x482412110c0a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x482412110c0a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n01798 (includeChild 96 n01800 (noneLeft _))) (by decide +kernel)
theorem n01802 : Solved ⟨9,0x60502412110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60502412110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01801 : Solved ⟨8,0x502412110c0a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x502412110c0a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n01802 (noneLeft _)) (by decide +kernel)
theorem n01803 : Solved ⟨8,0x602412110c0a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x602412110c0a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01752 : Solved ⟨7,0x2412110c0a0907,4,0x1000101160001010000000000⟩ :=
  fork (s:=⟨7,0x2412110c0a0907,4,0x1000101160001010000000000⟩) (includeChild 40 n01753 (includeChild 48 n01776 (includeChild 65 n01791 (includeChild 66 n01792 (includeChild 68 n01793 (includeChild 72 n01797 (includeChild 80 n01801 (includeChild 96 n01803 (noneLeft _))))))))) (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n01806 : Solved ⟨9,0x41302812110c0a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n01807 : Solved ⟨9,0x42302812110c0a0907,2,0x1000101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n01808 : Solved ⟨9,0x44302812110c0a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n01809 : Solved ⟨9,0x48302812110c0a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01811 : Solved ⟨10,0x6050302812110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050302812110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01810 : Solved ⟨9,0x50302812110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50302812110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01811 (noneLeft _)) (by decide +kernel)
theorem n01812 : Solved ⟨9,0x60302812110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60302812110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01805 : Solved ⟨8,0x302812110c0a0907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x302812110c0a0907,3,0x1000101160000000000000000⟩) (includeChild 65 n01806 (includeChild 66 n01807 (includeChild 68 n01808 (includeChild 72 n01809 (includeChild 80 n01810 (includeChild 96 n01812 (noneLeft _))))))) (by decide +kernel)
theorem n01813 : Solved ⟨8,0x412812110c0a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n01814 : Solved ⟨8,0x422812110c0a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n01815 : Solved ⟨8,0x442812110c0a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n01816 : Solved ⟨8,0x482812110c0a0907,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01818 : Solved ⟨9,0x60502812110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60502812110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01817 : Solved ⟨8,0x502812110c0a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x502812110c0a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n01818 (noneLeft _)) (by decide +kernel)
theorem n01819 : Solved ⟨8,0x602812110c0a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x602812110c0a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01804 : Solved ⟨7,0x2812110c0a0907,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x2812110c0a0907,4,0x1000101160001000000000000⟩) (includeChild 48 n01805 (includeChild 65 n01813 (includeChild 66 n01814 (includeChild 68 n01815 (includeChild 72 n01816 (includeChild 80 n01817 (includeChild 96 n01819 (noneLeft _)))))))) (by decide +kernel)
theorem n01821 : Solved ⟨8,0x413012110c0a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n01822 : Solved ⟨8,0x423012110c0a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n01823 : Solved ⟨8,0x443012110c0a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n01824 : Solved ⟨8,0x483012110c0a0907,3,0x1000100000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n01826 : Solved ⟨9,0x60503012110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60503012110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01825 : Solved ⟨8,0x503012110c0a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x503012110c0a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n01826 (noneLeft _)) (by decide +kernel)
theorem n01827 : Solved ⟨8,0x603012110c0a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x603012110c0a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01820 : Solved ⟨7,0x3012110c0a0907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x3012110c0a0907,4,0x1000101160000000000000000⟩) (includeChild 65 n01821 (includeChild 66 n01822 (includeChild 68 n01823 (includeChild 72 n01824 (includeChild 80 n01825 (includeChild 96 n01827 (noneLeft _))))))) (by decide +kernel)
theorem n01828 : Solved ⟨7,0x4112110c0a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n01829 : Solved ⟨7,0x4212110c0a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n01830 : Solved ⟨7,0x4412110c0a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n01831 : Solved ⟨7,0x4812110c0a0907,4,0x1000100000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n01832 : Solved ⟨7,0x5012110c0a0907,4,0x1000000000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n01833 : Solved ⟨7,0x6012110c0a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x6012110c0a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01834 : Solved ⟨6,0x14110c0a0907,5,0x1000101160001011601000000⟩ :=
  smaller 0x542310 0x6543120 5 (by decide +kernel)
theorem n01837 : Solved ⟨8,0x222118110c0a0907,3,0x1000101160001011000000000⟩ :=
  smaller 0x54763210 0x6453210 5 (by decide +kernel)
theorem n01838 : Solved ⟨8,0x242118110c0a0907,3,0x1000101160001010000000000⟩ :=
  smaller 0x54763210 0x6453210 5 (by decide +kernel)
theorem n01839 : Solved ⟨8,0x282118110c0a0907,3,0x1000101160001000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01841 : Solved ⟨9,0x41302118110c0a0907,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01843 : Solved ⟨10,0x4442302118110c0a0907,1,0x1000101000000000000000000⟩ :=
  smaller 0x7654983120 0x5463201 5 (by decide +kernel)
theorem n01844 : Solved ⟨10,0x4842302118110c0a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01846 : Solved ⟨11,0x605042302118110c0a0907,0,0x0⟩ :=
  identify 726 0xdcefb3a768925410 0x2561430 (by decide +kernel)
theorem n01845 : Solved ⟨10,0x5042302118110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5042302118110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01846 (noneLeft _)) (by decide +kernel)
theorem n01847 : Solved ⟨10,0x6042302118110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6042302118110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01842 : Solved ⟨9,0x42302118110c0a0907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42302118110c0a0907,2,0x1000101100000000000000000⟩) (includeChild 68 n01843 (includeChild 72 n01844 (includeChild 80 n01845 (includeChild 96 n01847 (noneLeft _))))) (by decide +kernel)
theorem n01848 : Solved ⟨9,0x44302118110c0a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x876542310 0x6543120 8 (by decide +kernel)
theorem n01849 : Solved ⟨9,0x48302118110c0a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01851 : Solved ⟨10,0x6050302118110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050302118110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01850 : Solved ⟨9,0x50302118110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50302118110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01851 (noneLeft _)) (by decide +kernel)
theorem n01852 : Solved ⟨9,0x60302118110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60302118110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01840 : Solved ⟨8,0x302118110c0a0907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x302118110c0a0907,3,0x1000101160000000000000000⟩) (includeChild 65 n01841 (includeChild 66 n01842 (includeChild 68 n01848 (includeChild 72 n01849 (includeChild 80 n01850 (includeChild 96 n01852 (noneLeft _))))))) (by decide +kernel)
theorem n01853 : Solved ⟨8,0x412118110c0a0907,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01855 : Solved ⟨9,0x44422118110c0a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x654873120 0x5463201 5 (by decide +kernel)
theorem n01856 : Solved ⟨9,0x48422118110c0a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01858 : Solved ⟨10,0x6050422118110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050422118110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01857 : Solved ⟨9,0x50422118110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50422118110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01858 (noneLeft _)) (by decide +kernel)
theorem n01859 : Solved ⟨9,0x60422118110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60422118110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01854 : Solved ⟨8,0x422118110c0a0907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x422118110c0a0907,3,0x1000101100000000000000000⟩) (includeChild 68 n01855 (includeChild 72 n01856 (includeChild 80 n01857 (includeChild 96 n01859 (noneLeft _))))) (by decide +kernel)
theorem n01860 : Solved ⟨8,0x442118110c0a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x76542310 0x6543120 7 (by decide +kernel)
theorem n01861 : Solved ⟨8,0x482118110c0a0907,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01863 : Solved ⟨9,0x60502118110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60502118110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01862 : Solved ⟨8,0x502118110c0a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x502118110c0a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n01863 (noneLeft _)) (by decide +kernel)
theorem n01864 : Solved ⟨8,0x602118110c0a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x602118110c0a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01836 : Solved ⟨7,0x2118110c0a0907,4,0x1000101160001011400000000⟩ :=
  fork (s:=⟨7,0x2118110c0a0907,4,0x1000101160001011400000000⟩) (includeChild 34 n01837 (includeChild 36 n01838 (includeChild 40 n01839 (includeChild 48 n01840 (includeChild 65 n01853 (includeChild 66 n01854 (includeChild 68 n01860 (includeChild 72 n01861 (includeChild 80 n01862 (includeChild 96 n01864 (noneLeft _))))))))))) (by decide +kernel)
theorem n01866 : Solved ⟨8,0x242218110c0a0907,3,0x1000101160001010000000000⟩ :=
  smaller 0x54763120 0x6453201 5 (by decide +kernel)
theorem n01867 : Solved ⟨8,0x282218110c0a0907,3,0x1000101160001000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01869 : Solved ⟨9,0x41302218110c0a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n01871 : Solved ⟨10,0x4442302218110c0a0907,1,0x1000101000000000000000000⟩ :=
  smaller 0x7698543210 0x5643210 7 (by decide +kernel)
theorem n01872 : Solved ⟨10,0x4842302218110c0a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01874 : Solved ⟨11,0x605042302218110c0a0907,0,0x0⟩ :=
  identify 723 0xdcefb3a769841520 0x2560431 (by decide +kernel)
theorem n01873 : Solved ⟨10,0x5042302218110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5042302218110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01874 (noneLeft _)) (by decide +kernel)
theorem n01875 : Solved ⟨10,0x6042302218110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6042302218110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01870 : Solved ⟨9,0x42302218110c0a0907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x42302218110c0a0907,2,0x1000101100000000000000000⟩) (includeChild 68 n01871 (includeChild 72 n01872 (includeChild 80 n01873 (includeChild 96 n01875 (noneLeft _))))) (by decide +kernel)
theorem n01877 : Solved ⟨10,0x4844302218110c0a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01879 : Solved ⟨11,0x605044302218110c0a0907,0,0x0⟩ :=
  identify 607 0xebdfca6714839250 0x5026134 (by decide +kernel)
theorem n01878 : Solved ⟨10,0x5044302218110c0a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x5044302218110c0a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n01879 (noneLeft _)) (by decide +kernel)
theorem n01880 : Solved ⟨10,0x6044302218110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6044302218110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01876 : Solved ⟨9,0x44302218110c0a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x44302218110c0a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n01877 (includeChild 80 n01878 (includeChild 96 n01880 (noneLeft _)))) (by decide +kernel)
theorem n01881 : Solved ⟨9,0x48302218110c0a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01883 : Solved ⟨10,0x6050302218110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050302218110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01882 : Solved ⟨9,0x50302218110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50302218110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01883 (noneLeft _)) (by decide +kernel)
theorem n01884 : Solved ⟨9,0x60302218110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60302218110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01868 : Solved ⟨8,0x302218110c0a0907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x302218110c0a0907,3,0x1000101160000000000000000⟩) (includeChild 65 n01869 (includeChild 66 n01870 (includeChild 68 n01876 (includeChild 72 n01881 (includeChild 80 n01882 (includeChild 96 n01884 (noneLeft _))))))) (by decide +kernel)
theorem n01885 : Solved ⟨8,0x412218110c0a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n01887 : Solved ⟨9,0x44422218110c0a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n01888 : Solved ⟨9,0x48422218110c0a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01889 : Solved ⟨9,0x50422218110c0a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n01890 : Solved ⟨9,0x60422218110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60422218110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01886 : Solved ⟨8,0x422218110c0a0907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x422218110c0a0907,3,0x1000101100000000000000000⟩) (includeChild 68 n01887 (includeChild 72 n01888 (includeChild 80 n01889 (includeChild 96 n01890 (noneLeft _))))) (by decide +kernel)
theorem n01892 : Solved ⟨9,0x48442218110c0a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01893 : Solved ⟨9,0x50442218110c0a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x687542310 0x5643120 7 (by decide +kernel)
theorem n01894 : Solved ⟨9,0x60442218110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60442218110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01891 : Solved ⟨8,0x442218110c0a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x442218110c0a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n01892 (includeChild 80 n01893 (includeChild 96 n01894 (noneLeft _)))) (by decide +kernel)
theorem n01895 : Solved ⟨8,0x482218110c0a0907,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01897 : Solved ⟨9,0x60502218110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60502218110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01896 : Solved ⟨8,0x502218110c0a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x502218110c0a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n01897 (noneLeft _)) (by decide +kernel)
theorem n01898 : Solved ⟨8,0x602218110c0a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x602218110c0a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01865 : Solved ⟨7,0x2218110c0a0907,4,0x1000101160001011000000000⟩ :=
  fork (s:=⟨7,0x2218110c0a0907,4,0x1000101160001011000000000⟩) (includeChild 36 n01866 (includeChild 40 n01867 (includeChild 48 n01868 (includeChild 65 n01885 (includeChild 66 n01886 (includeChild 68 n01891 (includeChild 72 n01895 (includeChild 80 n01896 (includeChild 96 n01898 (noneLeft _)))))))))) (by decide +kernel)
theorem n01899 : Solved ⟨7,0x2418110c0a0907,4,0x1000101160001010000000000⟩ :=
  smaller 0x6542310 0x6543120 6 (by decide +kernel)
theorem n01900 : Solved ⟨7,0x2818110c0a0907,4,0x1000101160001000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01902 : Solved ⟨8,0x413018110c0a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n01903 : Solved ⟨8,0x423018110c0a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n01904 : Solved ⟨8,0x443018110c0a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n01905 : Solved ⟨8,0x483018110c0a0907,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01907 : Solved ⟨9,0x60503018110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60503018110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01906 : Solved ⟨8,0x503018110c0a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x503018110c0a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n01907 (noneLeft _)) (by decide +kernel)
theorem n01908 : Solved ⟨8,0x603018110c0a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x603018110c0a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01901 : Solved ⟨7,0x3018110c0a0907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x3018110c0a0907,4,0x1000101160000000000000000⟩) (includeChild 65 n01902 (includeChild 66 n01903 (includeChild 68 n01904 (includeChild 72 n01905 (includeChild 80 n01906 (includeChild 96 n01908 (noneLeft _))))))) (by decide +kernel)
theorem n01909 : Solved ⟨7,0x4118110c0a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n01910 : Solved ⟨7,0x4218110c0a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n01911 : Solved ⟨7,0x4418110c0a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n01912 : Solved ⟨7,0x4818110c0a0907,4,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01913 : Solved ⟨7,0x5018110c0a0907,4,0x1000000000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n01914 : Solved ⟨7,0x6018110c0a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x6018110c0a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01835 : Solved ⟨6,0x18110c0a0907,5,0x1000101160001011600000000⟩ :=
  fork (s:=⟨6,0x18110c0a0907,5,0x1000101160001011600000000⟩) (includeChild 33 n01836 (includeChild 34 n01865 (includeChild 36 n01899 (includeChild 40 n01900 (includeChild 48 n01901 (includeChild 65 n01909 (includeChild 66 n01910 (includeChild 68 n01911 (includeChild 72 n01912 (includeChild 80 n01913 (includeChild 96 n01914 (noneLeft _)))))))))))) (by decide +kernel)
theorem n01916 : Solved ⟨7,0x2221110c0a0907,4,0x1000101160001011000000000⟩ :=
  smaller 0x4653210 0x6453210 5 (by decide +kernel)
theorem n01917 : Solved ⟨7,0x2421110c0a0907,4,0x1000101160001010000000000⟩ :=
  smaller 0x4653210 0x6453210 5 (by decide +kernel)
theorem n01918 : Solved ⟨7,0x2821110c0a0907,4,0x1000101160001000000000000⟩ :=
  smaller 0x4653210 0x6453210 5 (by decide +kernel)
theorem n01920 : Solved ⟨8,0x413021110c0a0907,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01922 : Solved ⟨9,0x44423021110c0a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x654873120 0x5463201 5 (by decide +kernel)
theorem n01923 : Solved ⟨9,0x48423021110c0a0907,2,0x1000100000000000000000000⟩ :=
  smaller 0x654873120 0x5463201 5 (by decide +kernel)
theorem n01925 : Solved ⟨10,0x6050423021110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050423021110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01924 : Solved ⟨9,0x50423021110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50423021110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01925 (noneLeft _)) (by decide +kernel)
theorem n01926 : Solved ⟨9,0x60423021110c0a0907,2,0x0⟩ :=
  smaller 0x876453210 0x6453210 8 (by decide +kernel)
theorem n01921 : Solved ⟨8,0x423021110c0a0907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x423021110c0a0907,3,0x1000101100000000000000000⟩) (includeChild 68 n01922 (includeChild 72 n01923 (includeChild 80 n01924 (includeChild 96 n01926 (noneLeft _))))) (by decide +kernel)
theorem n01927 : Solved ⟨8,0x443021110c0a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x76542310 0x6543120 7 (by decide +kernel)
theorem n01930 : Solved ⟨10,0x6050483021110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050483021110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01929 : Solved ⟨9,0x50483021110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50483021110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01930 (noneLeft _)) (by decide +kernel)
theorem n01931 : Solved ⟨9,0x60483021110c0a0907,2,0x0⟩ :=
  smaller 0x876453210 0x6453210 8 (by decide +kernel)
theorem n01928 : Solved ⟨8,0x483021110c0a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x483021110c0a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n01929 (includeChild 96 n01931 (noneLeft _))) (by decide +kernel)
theorem n01933 : Solved ⟨9,0x60503021110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60503021110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01932 : Solved ⟨8,0x503021110c0a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x503021110c0a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n01933 (noneLeft _)) (by decide +kernel)
theorem n01934 : Solved ⟨8,0x603021110c0a0907,3,0x0⟩ :=
  smaller 0x76453210 0x6453210 7 (by decide +kernel)
theorem n01919 : Solved ⟨7,0x3021110c0a0907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x3021110c0a0907,4,0x1000101160000000000000000⟩) (includeChild 65 n01920 (includeChild 66 n01921 (includeChild 68 n01927 (includeChild 72 n01928 (includeChild 80 n01932 (includeChild 96 n01934 (noneLeft _))))))) (by decide +kernel)
theorem n01935 : Solved ⟨7,0x4121110c0a0907,4,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n01937 : Solved ⟨8,0x444221110c0a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x54763120 0x5463201 5 (by decide +kernel)
theorem n01938 : Solved ⟨8,0x484221110c0a0907,3,0x1000100000000000000000000⟩ :=
  smaller 0x54763120 0x5463201 5 (by decide +kernel)
theorem n01940 : Solved ⟨9,0x60504221110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60504221110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01939 : Solved ⟨8,0x504221110c0a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504221110c0a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n01940 (noneLeft _)) (by decide +kernel)
theorem n01941 : Solved ⟨8,0x604221110c0a0907,3,0x0⟩ :=
  smaller 0x76453210 0x6453210 7 (by decide +kernel)
theorem n01936 : Solved ⟨7,0x4221110c0a0907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x4221110c0a0907,4,0x1000101100000000000000000⟩) (includeChild 68 n01937 (includeChild 72 n01938 (includeChild 80 n01939 (includeChild 96 n01941 (noneLeft _))))) (by decide +kernel)
theorem n01942 : Solved ⟨7,0x4421110c0a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x6542310 0x6543120 6 (by decide +kernel)
theorem n01945 : Solved ⟨9,0x60504821110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60504821110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01944 : Solved ⟨8,0x504821110c0a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504821110c0a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n01945 (noneLeft _)) (by decide +kernel)
theorem n01946 : Solved ⟨8,0x604821110c0a0907,3,0x0⟩ :=
  smaller 0x76453210 0x6453210 7 (by decide +kernel)
theorem n01943 : Solved ⟨7,0x4821110c0a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4821110c0a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n01944 (includeChild 96 n01946 (noneLeft _))) (by decide +kernel)
theorem n01948 : Solved ⟨8,0x605021110c0a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x605021110c0a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01947 : Solved ⟨7,0x5021110c0a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5021110c0a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n01948 (noneLeft _)) (by decide +kernel)
theorem n01949 : Solved ⟨7,0x6021110c0a0907,4,0x0⟩ :=
  smaller 0x6453210 0x6453210 6 (by decide +kernel)
theorem n01915 : Solved ⟨6,0x21110c0a0907,5,0x1000101160001011400000000⟩ :=
  fork (s:=⟨6,0x21110c0a0907,5,0x1000101160001011400000000⟩) (includeChild 34 n01916 (includeChild 36 n01917 (includeChild 40 n01918 (includeChild 48 n01919 (includeChild 65 n01935 (includeChild 66 n01936 (includeChild 68 n01942 (includeChild 72 n01943 (includeChild 80 n01947 (includeChild 96 n01949 (noneLeft _))))))))))) (by decide +kernel)
theorem n01951 : Solved ⟨7,0x2422110c0a0907,4,0x1000101160001010000000000⟩ :=
  smaller 0x4653120 0x6453201 5 (by decide +kernel)
theorem n01952 : Solved ⟨7,0x2822110c0a0907,4,0x1000101160001000000000000⟩ :=
  smaller 0x4653120 0x6453201 5 (by decide +kernel)
theorem n01954 : Solved ⟨8,0x413022110c0a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n01955 : Solved ⟨8,0x423022110c0a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x76453120 0x6453201 7 (by decide +kernel)
theorem n01957 : Solved ⟨9,0x48443022110c0a0907,2,0x1000100000000000000000000⟩ :=
  smaller 0x658742310 0x5643120 6 (by decide +kernel)
theorem n01959 : Solved ⟨10,0x6050443022110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050443022110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01958 : Solved ⟨9,0x50443022110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50443022110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01959 (noneLeft _)) (by decide +kernel)
theorem n01960 : Solved ⟨9,0x60443022110c0a0907,2,0x0⟩ :=
  smaller 0x876453120 0x6453201 8 (by decide +kernel)
theorem n01956 : Solved ⟨8,0x443022110c0a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x443022110c0a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n01957 (includeChild 80 n01958 (includeChild 96 n01960 (noneLeft _)))) (by decide +kernel)
theorem n01963 : Solved ⟨10,0x6050483022110c0a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x6050483022110c0a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01962 : Solved ⟨9,0x50483022110c0a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x50483022110c0a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n01963 (noneLeft _)) (by decide +kernel)
theorem n01964 : Solved ⟨9,0x60483022110c0a0907,2,0x0⟩ :=
  smaller 0x876453120 0x6453201 8 (by decide +kernel)
theorem n01961 : Solved ⟨8,0x483022110c0a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x483022110c0a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n01962 (includeChild 96 n01964 (noneLeft _))) (by decide +kernel)
theorem n01966 : Solved ⟨9,0x60503022110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60503022110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01965 : Solved ⟨8,0x503022110c0a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x503022110c0a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n01966 (noneLeft _)) (by decide +kernel)
theorem n01967 : Solved ⟨8,0x603022110c0a0907,3,0x0⟩ :=
  smaller 0x76453120 0x6453201 7 (by decide +kernel)
theorem n01953 : Solved ⟨7,0x3022110c0a0907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x3022110c0a0907,4,0x1000101160000000000000000⟩) (includeChild 65 n01954 (includeChild 66 n01955 (includeChild 68 n01956 (includeChild 72 n01961 (includeChild 80 n01965 (includeChild 96 n01967 (noneLeft _))))))) (by decide +kernel)
theorem n01968 : Solved ⟨7,0x4122110c0a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n01969 : Solved ⟨7,0x4222110c0a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x6453120 0x6453201 6 (by decide +kernel)
theorem n01971 : Solved ⟨8,0x484422110c0a0907,3,0x1000100000000000000000000⟩ :=
  smaller 0x57642310 0x5643120 6 (by decide +kernel)
theorem n01972 : Solved ⟨8,0x504422110c0a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x57642310 0x5643120 6 (by decide +kernel)
theorem n01973 : Solved ⟨8,0x604422110c0a0907,3,0x0⟩ :=
  smaller 0x76453120 0x6453201 7 (by decide +kernel)
theorem n01970 : Solved ⟨7,0x4422110c0a0907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x4422110c0a0907,4,0x1000101000000000000000000⟩) (includeChild 72 n01971 (includeChild 80 n01972 (includeChild 96 n01973 (noneLeft _)))) (by decide +kernel)
theorem n01976 : Solved ⟨9,0x60504822110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60504822110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01975 : Solved ⟨8,0x504822110c0a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x504822110c0a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n01976 (noneLeft _)) (by decide +kernel)
theorem n01977 : Solved ⟨8,0x604822110c0a0907,3,0x0⟩ :=
  smaller 0x76453120 0x6453201 7 (by decide +kernel)
theorem n01974 : Solved ⟨7,0x4822110c0a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x4822110c0a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n01975 (includeChild 96 n01977 (noneLeft _))) (by decide +kernel)
theorem n01979 : Solved ⟨8,0x605022110c0a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x605022110c0a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01978 : Solved ⟨7,0x5022110c0a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5022110c0a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n01979 (noneLeft _)) (by decide +kernel)
theorem n01980 : Solved ⟨7,0x6022110c0a0907,4,0x0⟩ :=
  smaller 0x6453120 0x6453201 6 (by decide +kernel)
theorem n01950 : Solved ⟨6,0x22110c0a0907,5,0x1000101160001011000000000⟩ :=
  fork (s:=⟨6,0x22110c0a0907,5,0x1000101160001011000000000⟩) (includeChild 36 n01951 (includeChild 40 n01952 (includeChild 48 n01953 (includeChild 65 n01968 (includeChild 66 n01969 (includeChild 68 n01970 (includeChild 72 n01974 (includeChild 80 n01978 (includeChild 96 n01980 (noneLeft _)))))))))) (by decide +kernel)
theorem n01981 : Solved ⟨6,0x24110c0a0907,5,0x1000101160001010000000000⟩ :=
  smaller 0x542310 0x6543120 5 (by decide +kernel)
theorem n01984 : Solved ⟨8,0x413028110c0a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n01985 : Solved ⟨8,0x423028110c0a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n01986 : Solved ⟨8,0x443028110c0a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n01987 : Solved ⟨8,0x483028110c0a0907,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01989 : Solved ⟨9,0x60503028110c0a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x60503028110c0a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01988 : Solved ⟨8,0x503028110c0a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x503028110c0a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n01989 (noneLeft _)) (by decide +kernel)
theorem n01990 : Solved ⟨8,0x603028110c0a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x603028110c0a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01983 : Solved ⟨7,0x3028110c0a0907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x3028110c0a0907,4,0x1000101160000000000000000⟩) (includeChild 65 n01984 (includeChild 66 n01985 (includeChild 68 n01986 (includeChild 72 n01987 (includeChild 80 n01988 (includeChild 96 n01990 (noneLeft _))))))) (by decide +kernel)
theorem n01991 : Solved ⟨7,0x4128110c0a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n01992 : Solved ⟨7,0x4228110c0a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n01993 : Solved ⟨7,0x4428110c0a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n01994 : Solved ⟨7,0x4828110c0a0907,4,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n01996 : Solved ⟨8,0x605028110c0a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x605028110c0a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01995 : Solved ⟨7,0x5028110c0a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5028110c0a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n01996 (noneLeft _)) (by decide +kernel)
theorem n01997 : Solved ⟨7,0x6028110c0a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x6028110c0a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01982 : Solved ⟨6,0x28110c0a0907,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x28110c0a0907,5,0x1000101160001000000000000⟩) (includeChild 48 n01983 (includeChild 65 n01991 (includeChild 66 n01992 (includeChild 68 n01993 (includeChild 72 n01994 (includeChild 80 n01995 (includeChild 96 n01997 (noneLeft _)))))))) (by decide +kernel)
theorem n01999 : Solved ⟨7,0x4130110c0a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n02000 : Solved ⟨7,0x4230110c0a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n02001 : Solved ⟨7,0x4430110c0a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n02002 : Solved ⟨7,0x4830110c0a0907,4,0x1000100000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n02004 : Solved ⟨8,0x605030110c0a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x605030110c0a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02003 : Solved ⟨7,0x5030110c0a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5030110c0a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n02004 (noneLeft _)) (by decide +kernel)
theorem n02005 : Solved ⟨7,0x6030110c0a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x6030110c0a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n01998 : Solved ⟨6,0x30110c0a0907,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x30110c0a0907,5,0x1000101160000000000000000⟩) (includeChild 65 n01999 (includeChild 66 n02000 (includeChild 68 n02001 (includeChild 72 n02002 (includeChild 80 n02003 (includeChild 96 n02005 (noneLeft _))))))) (by decide +kernel)
theorem n02006 : Solved ⟨6,0x41110c0a0907,5,0x1000101140000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02007 : Solved ⟨6,0x42110c0a0907,5,0x1000101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02008 : Solved ⟨6,0x44110c0a0907,5,0x1000101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02009 : Solved ⟨6,0x48110c0a0907,5,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02010 : Solved ⟨6,0x50110c0a0907,5,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02011 : Solved ⟨6,0x60110c0a0907,5,0x0⟩ :=
  fork (s:=⟨6,0x60110c0a0907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02012 : Solved ⟨5,0x120c0a0907,6,0x1000101160001011601100000⟩ :=
  smaller 0x43120 0x6543201 4 (by decide +kernel)
theorem n02013 : Solved ⟨5,0x140c0a0907,6,0x1000101160001011601000000⟩ :=
  smaller 0x42310 0x6543120 4 (by decide +kernel)
theorem n02015 : Solved ⟨6,0x21180c0a0907,5,0x1000101160001011400000000⟩ :=
  smaller 0x453210 0x6453210 4 (by decide +kernel)
theorem n02016 : Solved ⟨6,0x22180c0a0907,5,0x1000101160001011000000000⟩ :=
  smaller 0x453210 0x6453210 4 (by decide +kernel)
theorem n02017 : Solved ⟨6,0x24180c0a0907,5,0x1000101160001010000000000⟩ :=
  smaller 0x453210 0x6453210 4 (by decide +kernel)
theorem n02018 : Solved ⟨6,0x28180c0a0907,5,0x1000101160001000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02020 : Solved ⟨7,0x4130180c0a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n02021 : Solved ⟨7,0x4230180c0a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n02022 : Solved ⟨7,0x4430180c0a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n02023 : Solved ⟨7,0x4830180c0a0907,4,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02025 : Solved ⟨8,0x605030180c0a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x605030180c0a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02024 : Solved ⟨7,0x5030180c0a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x5030180c0a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n02025 (noneLeft _)) (by decide +kernel)
theorem n02026 : Solved ⟨7,0x6030180c0a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x6030180c0a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02019 : Solved ⟨6,0x30180c0a0907,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x30180c0a0907,5,0x1000101160000000000000000⟩) (includeChild 65 n02020 (includeChild 66 n02021 (includeChild 68 n02022 (includeChild 72 n02023 (includeChild 80 n02024 (includeChild 96 n02026 (noneLeft _))))))) (by decide +kernel)
theorem n02027 : Solved ⟨6,0x41180c0a0907,5,0x1000101140000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02028 : Solved ⟨6,0x42180c0a0907,5,0x1000101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02029 : Solved ⟨6,0x44180c0a0907,5,0x1000101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02030 : Solved ⟨6,0x48180c0a0907,5,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02031 : Solved ⟨6,0x50180c0a0907,5,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02032 : Solved ⟨6,0x60180c0a0907,5,0x0⟩ :=
  fork (s:=⟨6,0x60180c0a0907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02014 : Solved ⟨5,0x180c0a0907,6,0x1000101160001011600000000⟩ :=
  fork (s:=⟨5,0x180c0a0907,6,0x1000101160001011600000000⟩) (includeChild 33 n02015 (includeChild 34 n02016 (includeChild 36 n02017 (includeChild 40 n02018 (includeChild 48 n02019 (includeChild 65 n02027 (includeChild 66 n02028 (includeChild 68 n02029 (includeChild 72 n02030 (includeChild 80 n02031 (includeChild 96 n02032 (noneLeft _)))))))))))) (by decide +kernel)
theorem n02033 : Solved ⟨5,0x210c0a0907,6,0x1000101160001011400000000⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n02034 : Solved ⟨5,0x220c0a0907,6,0x1000101160001011000000000⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n02035 : Solved ⟨5,0x240c0a0907,6,0x1000101160001010000000000⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n02036 : Solved ⟨5,0x280c0a0907,6,0x1000101160001000000000000⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n02038 : Solved ⟨6,0x41300c0a0907,5,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n02039 : Solved ⟨6,0x42300c0a0907,5,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n02040 : Solved ⟨6,0x44300c0a0907,5,0x1000101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n02041 : Solved ⟨6,0x48300c0a0907,5,0x1000100000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n02043 : Solved ⟨7,0x6050300c0a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x6050300c0a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02042 : Solved ⟨6,0x50300c0a0907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x50300c0a0907,5,0x1000000000000000000000000⟩) (includeChild 96 n02043 (noneLeft _)) (by decide +kernel)
theorem n02044 : Solved ⟨6,0x60300c0a0907,5,0x0⟩ :=
  smaller 0x543210 0x6453210 5 (by decide +kernel)
theorem n02037 : Solved ⟨5,0x300c0a0907,6,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x300c0a0907,6,0x1000101160000000000000000⟩) (includeChild 65 n02038 (includeChild 66 n02039 (includeChild 68 n02040 (includeChild 72 n02041 (includeChild 80 n02042 (includeChild 96 n02044 (noneLeft _))))))) (by decide +kernel)
theorem n02045 : Solved ⟨5,0x410c0a0907,6,0x1000101140000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n02046 : Solved ⟨5,0x420c0a0907,6,0x1000101100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n02047 : Solved ⟨5,0x440c0a0907,6,0x1000101000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n02048 : Solved ⟨5,0x480c0a0907,6,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n02049 : Solved ⟨5,0x500c0a0907,6,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n02050 : Solved ⟨5,0x600c0a0907,6,0x0⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n02053 : Solved ⟨6,0x1412110a0907,5,0x1000101160001011601000000⟩ :=
  smaller 0x215430 0x6534210 3 (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n02057 : Solved ⟨9,0x2422211812110a0907,2,0x1000101160001010000000000⟩ :=
  smaller 0x543876210 0x6453210 5 (by decide +kernel)
theorem n02060 : Solved ⟨11,0x41302822211812110a0907,0,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02061 : Solved ⟨11,0x42302822211812110a0907,0,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n02062 : Solved ⟨11,0x44302822211812110a0907,0,0x1000101000000000000000000⟩ :=
  identify 946 0xfedcba5943821760 0x6243510 (by decide +kernel)
theorem n02063 : Solved ⟨11,0x48302822211812110a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02064 : Solved ⟨11,0x50302822211812110a0907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02065 : Solved ⟨11,0x60302822211812110a0907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n02059 : Solved ⟨10,0x302822211812110a0907,1,0x1000101160000000000000000⟩ :=
  fork (s:=⟨10,0x302822211812110a0907,1,0x1000101160000000000000000⟩) (includeChild 65 n02060 (includeChild 66 n02061 (includeChild 68 n02062 (includeChild 72 n02063 (includeChild 80 n02064 (includeChild 96 n02065 (noneLeft _))))))) (by decide +kernel)
theorem n02066 : Solved ⟨10,0x412822211812110a0907,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02067 : Solved ⟨10,0x422822211812110a0907,1,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n02069 : Solved ⟨11,0x48442822211812110a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02070 : Solved ⟨11,0x50442822211812110a0907,0,0x1000000000000000000000000⟩ :=
  identify 951 0xfecbd9a876215430 0x6253104 (by decide +kernel)
theorem n02071 : Solved ⟨11,0x60442822211812110a0907,0,0x0⟩ :=
  smaller 0xa9543876210 0x6453210 10 (by decide +kernel)
theorem n02068 : Solved ⟨10,0x442822211812110a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x442822211812110a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n02069 (includeChild 80 n02070 (includeChild 96 n02071 (noneLeft _)))) (by decide +kernel)
theorem n02072 : Solved ⟨10,0x482822211812110a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02074 : Solved ⟨11,0x60502822211812110a0907,0,0x0⟩ :=
  identify 199 0xdcbfe9a582143760 0x2634510 (by decide +kernel)
theorem n02073 : Solved ⟨10,0x502822211812110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x502822211812110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02074 (noneLeft _)) (by decide +kernel)
theorem n02075 : Solved ⟨10,0x602822211812110a0907,1,0x0⟩ :=
  smaller 0x9543876210 0x6453210 9 (by decide +kernel)
theorem n02058 : Solved ⟨9,0x2822211812110a0907,2,0x1000101160001000000000000⟩ :=
  fork (s:=⟨9,0x2822211812110a0907,2,0x1000101160001000000000000⟩) (includeChild 48 n02059 (includeChild 65 n02066 (includeChild 66 n02067 (includeChild 68 n02068 (includeChild 72 n02072 (includeChild 80 n02073 (includeChild 96 n02075 (noneLeft _)))))))) (by decide +kernel)
theorem n02076 : Solved ⟨9,0x3022211812110a0907,2,0x1000101160000000000000000⟩ :=
  smaller 0x876521430 0x6534210 8 (by decide +kernel)
theorem n02077 : Solved ⟨9,0x4122211812110a0907,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02078 : Solved ⟨9,0x4222211812110a0907,2,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n02081 : Solved ⟨11,0x50484422211812110a0907,0,0x1000000000000000000000000⟩ :=
  identify 139 0xedcbf7689a521430 0x5263410 (by decide +kernel)
theorem n02082 : Solved ⟨11,0x60484422211812110a0907,0,0x0⟩ :=
  identify 585 0xcbdef8543a769210 0x2456310 (by decide +kernel)
theorem n02080 : Solved ⟨10,0x484422211812110a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x484422211812110a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n02081 (includeChild 96 n02082 (noneLeft _))) (by decide +kernel)
theorem n02083 : Solved ⟨10,0x504422211812110a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x9876521430 0x6534210 9 (by decide +kernel)
theorem n02084 : Solved ⟨10,0x604422211812110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604422211812110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02079 : Solved ⟨9,0x4422211812110a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4422211812110a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n02080 (includeChild 80 n02083 (includeChild 96 n02084 (noneLeft _)))) (by decide +kernel)
theorem n02087 : Solved ⟨11,0x60504822211812110a0907,0,0x0⟩ :=
  identify 215 0xdcbefa7689521430 0x2563410 (by decide +kernel)
theorem n02086 : Solved ⟨10,0x504822211812110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504822211812110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02087 (noneLeft _)) (by decide +kernel)
theorem n02088 : Solved ⟨10,0x604822211812110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604822211812110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02085 : Solved ⟨9,0x4822211812110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4822211812110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02086 (includeChild 96 n02088 (noneLeft _))) (by decide +kernel)
theorem n02089 : Solved ⟨9,0x5022211812110a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x876521430 0x6534210 8 (by decide +kernel)
theorem n02090 : Solved ⟨9,0x6022211812110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6022211812110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02056 : Solved ⟨8,0x22211812110a0907,3,0x1000101160001011000000000⟩ :=
  fork (s:=⟨8,0x22211812110a0907,3,0x1000101160001011000000000⟩) (includeChild 36 n02057 (includeChild 40 n02058 (includeChild 48 n02076 (includeChild 65 n02077 (includeChild 66 n02078 (includeChild 68 n02079 (includeChild 72 n02085 (includeChild 80 n02089 (includeChild 96 n02090 (noneLeft _)))))))))) (by decide +kernel)
theorem n02094 : Solved ⟨11,0x41302824211812110a0907,0,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02095 : Solved ⟨11,0x42302824211812110a0907,0,0x1000101100000000000000000⟩ :=
  identify 13 0xfedcba7593481260 0x6243501 (by decide +kernel)
theorem n02096 : Solved ⟨11,0x44302824211812110a0907,0,0x1000101000000000000000000⟩ :=
  identify 857 0xfedbca2478965130 0x6125340 (by decide +kernel)
theorem n02097 : Solved ⟨11,0x48302824211812110a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02098 : Solved ⟨11,0x50302824211812110a0907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02099 : Solved ⟨11,0x60302824211812110a0907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n02093 : Solved ⟨10,0x302824211812110a0907,1,0x1000101160000000000000000⟩ :=
  fork (s:=⟨10,0x302824211812110a0907,1,0x1000101160000000000000000⟩) (includeChild 65 n02094 (includeChild 66 n02095 (includeChild 68 n02096 (includeChild 72 n02097 (includeChild 80 n02098 (includeChild 96 n02099 (noneLeft _))))))) (by decide +kernel)
theorem n02100 : Solved ⟨10,0x412824211812110a0907,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02102 : Solved ⟨11,0x44422824211812110a0907,0,0x1000101000000000000000000⟩ :=
  identify 541 0xfecdba9534786120 0x6452301 (by decide +kernel)
theorem n02103 : Solved ⟨11,0x48422824211812110a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02104 : Solved ⟨11,0x50422824211812110a0907,0,0x1000000000000000000000000⟩ :=
  identify 144 0xfecbda9786152340 0x6253041 (by decide +kernel)
theorem n02105 : Solved ⟨11,0x60422824211812110a0907,0,0x0⟩ :=
  identify 65 0xfecbda9753418260 0x6243051 (by decide +kernel)
theorem n02101 : Solved ⟨10,0x422824211812110a0907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨10,0x422824211812110a0907,1,0x1000101100000000000000000⟩) (includeChild 68 n02102 (includeChild 72 n02103 (includeChild 80 n02104 (includeChild 96 n02105 (noneLeft _))))) (by decide +kernel)
theorem n02107 : Solved ⟨11,0x48442824211812110a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02108 : Solved ⟨11,0x50442824211812110a0907,0,0x1000000000000000000000000⟩ :=
  identify 547 0xfedbc9a786241530 0x6512304 (by decide +kernel)
theorem n02109 : Solved ⟨11,0x60442824211812110a0907,0,0x0⟩ :=
  identify 560 0xfedbc9a453271860 0x6412305 (by decide +kernel)
theorem n02106 : Solved ⟨10,0x442824211812110a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x442824211812110a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n02107 (includeChild 80 n02108 (includeChild 96 n02109 (noneLeft _)))) (by decide +kernel)
theorem n02110 : Solved ⟨10,0x482824211812110a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02112 : Solved ⟨11,0x60502824211812110a0907,0,0x0⟩ :=
  identify 173 0xfedcb9a724158360 0x6213045 (by decide +kernel)
theorem n02111 : Solved ⟨10,0x502824211812110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x502824211812110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02112 (noneLeft _)) (by decide +kernel)
theorem n02113 : Solved ⟨10,0x602824211812110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x602824211812110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02092 : Solved ⟨9,0x2824211812110a0907,2,0x1000101160001000000000000⟩ :=
  fork (s:=⟨9,0x2824211812110a0907,2,0x1000101160001000000000000⟩) (includeChild 48 n02093 (includeChild 65 n02100 (includeChild 66 n02101 (includeChild 68 n02106 (includeChild 72 n02110 (includeChild 80 n02111 (includeChild 96 n02113 (noneLeft _)))))))) (by decide +kernel)
theorem n02114 : Solved ⟨9,0x3024211812110a0907,2,0x1000101160000000000000000⟩ :=
  smaller 0x876521430 0x6534210 8 (by decide +kernel)
theorem n02115 : Solved ⟨9,0x4124211812110a0907,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02118 : Solved ⟨11,0x48444224211812110a0907,0,0x1000100000000000000000000⟩ :=
  smaller 0x76a98534120 0x5643201 8 (by decide +kernel)
theorem n02119 : Solved ⟨11,0x50444224211812110a0907,0,0x1000000000000000000000000⟩ :=
  smaller 0xa9876521430 0x6534210 10 (by decide +kernel)
theorem n02120 : Solved ⟨11,0x60444224211812110a0907,0,0x0⟩ :=
  identify 298 0xdefbc543a7698210 0x4562310 (by decide +kernel)
theorem n02117 : Solved ⟨10,0x444224211812110a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x444224211812110a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n02118 (includeChild 80 n02119 (includeChild 96 n02120 (noneLeft _)))) (by decide +kernel)
theorem n02122 : Solved ⟨11,0x50484224211812110a0907,0,0x1000000000000000000000000⟩ :=
  identify 949 0xedcbf769a8521430 0x5263410 (by decide +kernel)
theorem n02123 : Solved ⟨11,0x60484224211812110a0907,0,0x0⟩ :=
  identify 586 0xcbdfe7534a986120 0x2465301 (by decide +kernel)
theorem n02121 : Solved ⟨10,0x484224211812110a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x484224211812110a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n02122 (includeChild 96 n02123 (noneLeft _))) (by decide +kernel)
theorem n02124 : Solved ⟨10,0x504224211812110a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x9876521430 0x6534210 9 (by decide +kernel)
theorem n02125 : Solved ⟨10,0x604224211812110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604224211812110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02116 : Solved ⟨9,0x4224211812110a0907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x4224211812110a0907,2,0x1000101100000000000000000⟩) (includeChild 68 n02117 (includeChild 72 n02121 (includeChild 80 n02124 (includeChild 96 n02125 (noneLeft _))))) (by decide +kernel)
theorem n02128 : Solved ⟨11,0x50484424211812110a0907,0,0x1000000000000000000000000⟩ :=
  identify 546 0xedfbc7689a245130 0x5612340 (by decide +kernel)
theorem n02129 : Solved ⟨11,0x60484424211812110a0907,0,0x0⟩ :=
  identify 300 0xdefcb453a7689210 0x4562130 (by decide +kernel)
theorem n02127 : Solved ⟨10,0x484424211812110a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x484424211812110a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n02128 (includeChild 96 n02129 (noneLeft _))) (by decide +kernel)
theorem n02130 : Solved ⟨10,0x504424211812110a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x9876521430 0x6534210 9 (by decide +kernel)
theorem n02131 : Solved ⟨10,0x604424211812110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604424211812110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02126 : Solved ⟨9,0x4424211812110a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4424211812110a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n02127 (includeChild 80 n02130 (includeChild 96 n02131 (noneLeft _)))) (by decide +kernel)
theorem n02134 : Solved ⟨11,0x60504824211812110a0907,0,0x0⟩ :=
  identify 872 0xdcfeb7a986425310 0x2651430 (by decide +kernel)
theorem n02133 : Solved ⟨10,0x504824211812110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504824211812110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02134 (noneLeft _)) (by decide +kernel)
theorem n02135 : Solved ⟨10,0x604824211812110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604824211812110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02132 : Solved ⟨9,0x4824211812110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4824211812110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02133 (includeChild 96 n02135 (noneLeft _))) (by decide +kernel)
theorem n02136 : Solved ⟨9,0x5024211812110a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x876521430 0x6534210 8 (by decide +kernel)
theorem n02137 : Solved ⟨9,0x6024211812110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6024211812110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02091 : Solved ⟨8,0x24211812110a0907,3,0x1000101160001010000000000⟩ :=
  fork (s:=⟨8,0x24211812110a0907,3,0x1000101160001010000000000⟩) (includeChild 40 n02092 (includeChild 48 n02114 (includeChild 65 n02115 (includeChild 66 n02116 (includeChild 68 n02126 (includeChild 72 n02132 (includeChild 80 n02136 (includeChild 96 n02137 (noneLeft _))))))))) (by decide +kernel)
theorem n02140 : Solved ⟨10,0x413028211812110a0907,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02142 : Solved ⟨11,0x44423028211812110a0907,0,0x1000101000000000000000000⟩ :=
  smaller 0x876a9534120 0x5643201 7 (by decide +kernel)
theorem n02143 : Solved ⟨11,0x48423028211812110a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02144 : Solved ⟨11,0x50423028211812110a0907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02145 : Solved ⟨11,0x60423028211812110a0907,0,0x0⟩ :=
  identify 189 0xdcbfea9583471260 0x2643501 (by decide +kernel)
theorem n02141 : Solved ⟨10,0x423028211812110a0907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨10,0x423028211812110a0907,1,0x1000101100000000000000000⟩) (includeChild 68 n02142 (includeChild 72 n02143 (includeChild 80 n02144 (includeChild 96 n02145 (noneLeft _))))) (by decide +kernel)
theorem n02147 : Solved ⟨11,0x48443028211812110a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02148 : Solved ⟨11,0x50443028211812110a0907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02149 : Solved ⟨11,0x60443028211812110a0907,0,0x0⟩ :=
  identify 954 0xfedcb9a245173860 0x6213405 (by decide +kernel)
theorem n02146 : Solved ⟨10,0x443028211812110a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x443028211812110a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n02147 (includeChild 80 n02148 (includeChild 96 n02149 (noneLeft _)))) (by decide +kernel)
theorem n02150 : Solved ⟨10,0x483028211812110a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02151 : Solved ⟨10,0x503028211812110a0907,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02152 : Solved ⟨10,0x603028211812110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x603028211812110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02139 : Solved ⟨9,0x3028211812110a0907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x3028211812110a0907,2,0x1000101160000000000000000⟩) (includeChild 65 n02140 (includeChild 66 n02141 (includeChild 68 n02146 (includeChild 72 n02150 (includeChild 80 n02151 (includeChild 96 n02152 (noneLeft _))))))) (by decide +kernel)
theorem n02153 : Solved ⟨9,0x4128211812110a0907,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02155 : Solved ⟨10,0x444228211812110a0907,1,0x1000101000000000000000000⟩ :=
  smaller 0x7698534120 0x5643201 7 (by decide +kernel)
theorem n02156 : Solved ⟨10,0x484228211812110a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02158 : Solved ⟨11,0x60504228211812110a0907,0,0x0⟩ :=
  identify 216 0xdcbefa7698543210 0x2564310 (by decide +kernel)
theorem n02157 : Solved ⟨10,0x504228211812110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504228211812110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02158 (noneLeft _)) (by decide +kernel)
theorem n02159 : Solved ⟨10,0x604228211812110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604228211812110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02154 : Solved ⟨9,0x4228211812110a0907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x4228211812110a0907,2,0x1000101100000000000000000⟩) (includeChild 68 n02155 (includeChild 72 n02156 (includeChild 80 n02157 (includeChild 96 n02159 (noneLeft _))))) (by decide +kernel)
theorem n02161 : Solved ⟨10,0x484428211812110a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02163 : Solved ⟨11,0x60504428211812110a0907,0,0x0⟩ :=
  identify 871 0xdcefb8a769425310 0x2561430 (by decide +kernel)
theorem n02162 : Solved ⟨10,0x504428211812110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504428211812110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02163 (noneLeft _)) (by decide +kernel)
theorem n02164 : Solved ⟨10,0x604428211812110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604428211812110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02160 : Solved ⟨9,0x4428211812110a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4428211812110a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n02161 (includeChild 80 n02162 (includeChild 96 n02164 (noneLeft _)))) (by decide +kernel)
theorem n02165 : Solved ⟨9,0x4828211812110a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02167 : Solved ⟨10,0x605028211812110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605028211812110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02166 : Solved ⟨9,0x5028211812110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5028211812110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02167 (noneLeft _)) (by decide +kernel)
theorem n02168 : Solved ⟨9,0x6028211812110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6028211812110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02138 : Solved ⟨8,0x28211812110a0907,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨8,0x28211812110a0907,3,0x1000101160001000000000000⟩) (includeChild 48 n02139 (includeChild 65 n02153 (includeChild 66 n02154 (includeChild 68 n02160 (includeChild 72 n02165 (includeChild 80 n02166 (includeChild 96 n02168 (noneLeft _)))))))) (by decide +kernel)
theorem n02169 : Solved ⟨8,0x30211812110a0907,3,0x1000101160000000000000000⟩ :=
  smaller 0x76521430 0x6534210 7 (by decide +kernel)
theorem n02170 : Solved ⟨8,0x41211812110a0907,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02172 : Solved ⟨9,0x4442211812110a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x687534120 0x5643201 7 (by decide +kernel)
theorem n02173 : Solved ⟨9,0x4842211812110a0907,2,0x1000100000000000000000000⟩ :=
  smaller 0x687534120 0x5643201 7 (by decide +kernel)
theorem n02174 : Solved ⟨9,0x5042211812110a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x876521430 0x6534210 8 (by decide +kernel)
theorem n02175 : Solved ⟨9,0x6042211812110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6042211812110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02171 : Solved ⟨8,0x42211812110a0907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42211812110a0907,3,0x1000101100000000000000000⟩) (includeChild 68 n02172 (includeChild 72 n02173 (includeChild 80 n02174 (includeChild 96 n02175 (noneLeft _))))) (by decide +kernel)
theorem n02179 : Solved ⟨11,0x60504844211812110a0907,0,0x0⟩ :=
  identify 161 0xfedcba6724581930 0x5213460 (by decide +kernel)
theorem n02178 : Solved ⟨10,0x504844211812110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504844211812110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02179 (noneLeft _)) (by decide +kernel)
theorem n02180 : Solved ⟨10,0x604844211812110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604844211812110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02177 : Solved ⟨9,0x4844211812110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844211812110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02178 (includeChild 96 n02180 (noneLeft _))) (by decide +kernel)
theorem n02181 : Solved ⟨9,0x5044211812110a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x876521430 0x6534210 8 (by decide +kernel)
theorem n02182 : Solved ⟨9,0x6044211812110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6044211812110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02176 : Solved ⟨8,0x44211812110a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44211812110a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n02177 (includeChild 80 n02181 (includeChild 96 n02182 (noneLeft _)))) (by decide +kernel)
theorem n02185 : Solved ⟨10,0x605048211812110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048211812110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02184 : Solved ⟨9,0x5048211812110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048211812110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02185 (noneLeft _)) (by decide +kernel)
theorem n02186 : Solved ⟨9,0x6048211812110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048211812110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02183 : Solved ⟨8,0x48211812110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48211812110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02184 (includeChild 96 n02186 (noneLeft _))) (by decide +kernel)
theorem n02187 : Solved ⟨8,0x50211812110a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x76521430 0x6534210 7 (by decide +kernel)
theorem n02188 : Solved ⟨8,0x60211812110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60211812110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02055 : Solved ⟨7,0x211812110a0907,4,0x1000101160001011400000000⟩ :=
  fork (s:=⟨7,0x211812110a0907,4,0x1000101160001011400000000⟩) (includeChild 34 n02056 (includeChild 36 n02091 (includeChild 40 n02138 (includeChild 48 n02169 (includeChild 65 n02170 (includeChild 66 n02171 (includeChild 68 n02176 (includeChild 72 n02183 (includeChild 80 n02187 (includeChild 96 n02188 (noneLeft _))))))))))) (by decide +kernel)
theorem n02189 : Solved ⟨7,0x221812110a0907,4,0x1000101160001011000000000⟩ :=
  smaller 0x6534120 0x6543201 6 (by decide +kernel)
theorem n02193 : Solved ⟨10,0x413028241812110a0907,1,0x1000101140000000000000000⟩ :=
  smaller 0x8769543210 0x5643210 6 (by decide +kernel)
theorem n02194 : Solved ⟨10,0x423028241812110a0907,1,0x1000101100000000000000000⟩ :=
  smaller 0x8769543210 0x5643210 6 (by decide +kernel)
theorem n02196 : Solved ⟨11,0x48443028241812110a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02197 : Solved ⟨11,0x50443028241812110a0907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02198 : Solved ⟨11,0x60443028241812110a0907,0,0x0⟩ :=
  identify 576 0xfecbd9a241365780 0x6102345 (by decide +kernel)
theorem n02195 : Solved ⟨10,0x443028241812110a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x443028241812110a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n02196 (includeChild 80 n02197 (includeChild 96 n02198 (noneLeft _)))) (by decide +kernel)
theorem n02199 : Solved ⟨10,0x483028241812110a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02200 : Solved ⟨10,0x503028241812110a0907,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02201 : Solved ⟨10,0x603028241812110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x603028241812110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02192 : Solved ⟨9,0x3028241812110a0907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x3028241812110a0907,2,0x1000101160000000000000000⟩) (includeChild 65 n02193 (includeChild 66 n02194 (includeChild 68 n02195 (includeChild 72 n02199 (includeChild 80 n02200 (includeChild 96 n02201 (noneLeft _))))))) (by decide +kernel)
theorem n02202 : Solved ⟨9,0x4128241812110a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n02203 : Solved ⟨9,0x4228241812110a0907,2,0x1000101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n02205 : Solved ⟨10,0x484428241812110a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02207 : Solved ⟨11,0x60504428241812110a0907,0,0x0⟩ :=
  identify 605 0xecbfda6742318950 0x5106243 (by decide +kernel)
theorem n02206 : Solved ⟨10,0x504428241812110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504428241812110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02207 (noneLeft _)) (by decide +kernel)
theorem n02208 : Solved ⟨10,0x604428241812110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604428241812110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02204 : Solved ⟨9,0x4428241812110a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4428241812110a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n02205 (includeChild 80 n02206 (includeChild 96 n02208 (noneLeft _)))) (by decide +kernel)
theorem n02209 : Solved ⟨9,0x4828241812110a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02211 : Solved ⟨10,0x605028241812110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605028241812110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02210 : Solved ⟨9,0x5028241812110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5028241812110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02211 (noneLeft _)) (by decide +kernel)
theorem n02212 : Solved ⟨9,0x6028241812110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6028241812110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02191 : Solved ⟨8,0x28241812110a0907,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨8,0x28241812110a0907,3,0x1000101160001000000000000⟩) (includeChild 48 n02192 (includeChild 65 n02202 (includeChild 66 n02203 (includeChild 68 n02204 (includeChild 72 n02209 (includeChild 80 n02210 (includeChild 96 n02212 (noneLeft _)))))))) (by decide +kernel)
theorem n02213 : Solved ⟨8,0x30241812110a0907,3,0x1000101160000000000000000⟩ :=
  smaller 0x76521430 0x6534210 7 (by decide +kernel)
theorem n02214 : Solved ⟨8,0x41241812110a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n02215 : Solved ⟨8,0x42241812110a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n02217 : Solved ⟨9,0x4844241812110a0907,2,0x1000100000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n02218 : Solved ⟨9,0x5044241812110a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n02219 : Solved ⟨9,0x6044241812110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6044241812110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02216 : Solved ⟨8,0x44241812110a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44241812110a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n02217 (includeChild 80 n02218 (includeChild 96 n02219 (noneLeft _)))) (by decide +kernel)
theorem n02222 : Solved ⟨10,0x605048241812110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048241812110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02221 : Solved ⟨9,0x5048241812110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048241812110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02222 (noneLeft _)) (by decide +kernel)
theorem n02223 : Solved ⟨9,0x6048241812110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048241812110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02220 : Solved ⟨8,0x48241812110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48241812110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02221 (includeChild 96 n02223 (noneLeft _))) (by decide +kernel)
theorem n02224 : Solved ⟨8,0x50241812110a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x76521430 0x6534210 7 (by decide +kernel)
theorem n02225 : Solved ⟨8,0x60241812110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60241812110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02190 : Solved ⟨7,0x241812110a0907,4,0x1000101160001010000000000⟩ :=
  fork (s:=⟨7,0x241812110a0907,4,0x1000101160001010000000000⟩) (includeChild 40 n02191 (includeChild 48 n02213 (includeChild 65 n02214 (includeChild 66 n02215 (includeChild 68 n02216 (includeChild 72 n02220 (includeChild 80 n02224 (includeChild 96 n02225 (noneLeft _))))))))) (by decide +kernel)
theorem n02228 : Solved ⟨9,0x4130281812110a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n02229 : Solved ⟨9,0x4230281812110a0907,2,0x1000101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n02230 : Solved ⟨9,0x4430281812110a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n02231 : Solved ⟨9,0x4830281812110a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02232 : Solved ⟨9,0x5030281812110a0907,2,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02233 : Solved ⟨9,0x6030281812110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6030281812110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02227 : Solved ⟨8,0x30281812110a0907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x30281812110a0907,3,0x1000101160000000000000000⟩) (includeChild 65 n02228 (includeChild 66 n02229 (includeChild 68 n02230 (includeChild 72 n02231 (includeChild 80 n02232 (includeChild 96 n02233 (noneLeft _))))))) (by decide +kernel)
theorem n02234 : Solved ⟨8,0x41281812110a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n02235 : Solved ⟨8,0x42281812110a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n02236 : Solved ⟨8,0x44281812110a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n02237 : Solved ⟨8,0x48281812110a0907,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02239 : Solved ⟨9,0x6050281812110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050281812110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02238 : Solved ⟨8,0x50281812110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50281812110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02239 (noneLeft _)) (by decide +kernel)
theorem n02240 : Solved ⟨8,0x60281812110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60281812110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02226 : Solved ⟨7,0x281812110a0907,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x281812110a0907,4,0x1000101160001000000000000⟩) (includeChild 48 n02227 (includeChild 65 n02234 (includeChild 66 n02235 (includeChild 68 n02236 (includeChild 72 n02237 (includeChild 80 n02238 (includeChild 96 n02240 (noneLeft _)))))))) (by decide +kernel)
theorem n02241 : Solved ⟨7,0x301812110a0907,4,0x1000101160000000000000000⟩ :=
  smaller 0x6521430 0x6534210 6 (by decide +kernel)
theorem n02242 : Solved ⟨7,0x411812110a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n02243 : Solved ⟨7,0x421812110a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n02244 : Solved ⟨7,0x441812110a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n02245 : Solved ⟨7,0x481812110a0907,4,0x1000100000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n02246 : Solved ⟨7,0x501812110a0907,4,0x1000000000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n02247 : Solved ⟨7,0x601812110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x601812110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02054 : Solved ⟨6,0x1812110a0907,5,0x1000101160001011600000000⟩ :=
  fork (s:=⟨6,0x1812110a0907,5,0x1000101160001011600000000⟩) (includeChild 33 n02055 (includeChild 34 n02189 (includeChild 36 n02190 (includeChild 40 n02226 (includeChild 48 n02241 (includeChild 65 n02242 (includeChild 66 n02243 (includeChild 68 n02244 (includeChild 72 n02245 (includeChild 80 n02246 (includeChild 96 n02247 (noneLeft _)))))))))))) (by decide +kernel)
theorem n02250 : Solved ⟨8,0x24222112110a0907,3,0x1000101160001010000000000⟩ :=
  smaller 0x43765210 0x6453210 5 (by decide +kernel)
theorem n02251 : Solved ⟨8,0x28222112110a0907,3,0x1000101160001000000000000⟩ :=
  smaller 0x43765210 0x6453210 5 (by decide +kernel)
theorem n02252 : Solved ⟨8,0x30222112110a0907,3,0x1000101160000000000000000⟩ :=
  smaller 0x76521430 0x6534210 7 (by decide +kernel)
theorem n02253 : Solved ⟨8,0x41222112110a0907,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02254 : Solved ⟨8,0x42222112110a0907,3,0x1000101100000000000000000⟩ :=
  overfull 1 (by decide +kernel)
theorem n02258 : Solved ⟨11,0x60504844222112110a0907,0,0x0⟩ :=
  identify 331 0xcbfed7a659438210 0x2543610 (by decide +kernel)
theorem n02257 : Solved ⟨10,0x504844222112110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504844222112110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02258 (noneLeft _)) (by decide +kernel)
theorem n02259 : Solved ⟨10,0x604844222112110a0907,1,0x0⟩ :=
  smaller 0x9874365210 0x6453210 9 (by decide +kernel)
theorem n02256 : Solved ⟨9,0x4844222112110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844222112110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02257 (includeChild 96 n02259 (noneLeft _))) (by decide +kernel)
theorem n02260 : Solved ⟨9,0x5044222112110a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x876521430 0x6534210 8 (by decide +kernel)
theorem n02261 : Solved ⟨9,0x6044222112110a0907,2,0x0⟩ :=
  smaller 0x874365210 0x6453210 8 (by decide +kernel)
theorem n02255 : Solved ⟨8,0x44222112110a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44222112110a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n02256 (includeChild 80 n02260 (includeChild 96 n02261 (noneLeft _)))) (by decide +kernel)
theorem n02264 : Solved ⟨10,0x605048222112110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048222112110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02263 : Solved ⟨9,0x5048222112110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048222112110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02264 (noneLeft _)) (by decide +kernel)
theorem n02265 : Solved ⟨9,0x6048222112110a0907,2,0x0⟩ :=
  smaller 0x874365210 0x6453210 8 (by decide +kernel)
theorem n02262 : Solved ⟨8,0x48222112110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48222112110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02263 (includeChild 96 n02265 (noneLeft _))) (by decide +kernel)
theorem n02266 : Solved ⟨8,0x50222112110a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x76521430 0x6534210 7 (by decide +kernel)
theorem n02267 : Solved ⟨8,0x60222112110a0907,3,0x0⟩ :=
  smaller 0x74365210 0x6453210 7 (by decide +kernel)
theorem n02249 : Solved ⟨7,0x222112110a0907,4,0x1000101160001011000000000⟩ :=
  fork (s:=⟨7,0x222112110a0907,4,0x1000101160001011000000000⟩) (includeChild 36 n02250 (includeChild 40 n02251 (includeChild 48 n02252 (includeChild 65 n02253 (includeChild 66 n02254 (includeChild 68 n02255 (includeChild 72 n02262 (includeChild 80 n02266 (includeChild 96 n02267 (noneLeft _)))))))))) (by decide +kernel)
theorem n02271 : Solved ⟨10,0x413028242112110a0907,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02273 : Solved ⟨11,0x44423028242112110a0907,0,0x1000101000000000000000000⟩ :=
  identify 540 0xfedcba9834712650 0x6432501 (by decide +kernel)
theorem n02274 : Solved ⟨11,0x48423028242112110a0907,0,0x1000100000000000000000000⟩ :=
  identify 99 0xfecbda9683457120 0x6245031 (by decide +kernel)
theorem n02275 : Solved ⟨11,0x50423028242112110a0907,0,0x1000000000000000000000000⟩ :=
  smaller 0xa9786521430 0x6534210 10 (by decide +kernel)
theorem n02276 : Solved ⟨11,0x60423028242112110a0907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n02272 : Solved ⟨10,0x423028242112110a0907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨10,0x423028242112110a0907,1,0x1000101100000000000000000⟩) (includeChild 68 n02273 (includeChild 72 n02274 (includeChild 80 n02275 (includeChild 96 n02276 (noneLeft _))))) (by decide +kernel)
theorem n02278 : Solved ⟨11,0x48443028242112110a0907,0,0x1000100000000000000000000⟩ :=
  identify 559 0xfedbc9a483265710 0x6412503 (by decide +kernel)
theorem n02279 : Solved ⟨11,0x50443028242112110a0907,0,0x1000000000000000000000000⟩ :=
  smaller 0xa9786521430 0x6534210 10 (by decide +kernel)
theorem n02280 : Solved ⟨11,0x60443028242112110a0907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n02277 : Solved ⟨10,0x443028242112110a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x443028242112110a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n02278 (includeChild 80 n02279 (includeChild 96 n02280 (noneLeft _)))) (by decide +kernel)
theorem n02282 : Solved ⟨11,0x50483028242112110a0907,0,0x1000000000000000000000000⟩ :=
  identify 176 0xfedcb9a624578130 0x6215034 (by decide +kernel)
theorem n02283 : Solved ⟨11,0x60483028242112110a0907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n02281 : Solved ⟨10,0x483028242112110a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x483028242112110a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n02282 (includeChild 96 n02283 (noneLeft _))) (by decide +kernel)
theorem n02284 : Solved ⟨10,0x503028242112110a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x9786521430 0x6534210 9 (by decide +kernel)
theorem n02285 : Solved ⟨10,0x603028242112110a0907,1,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n02270 : Solved ⟨9,0x3028242112110a0907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x3028242112110a0907,2,0x1000101160000000000000000⟩) (includeChild 65 n02271 (includeChild 66 n02272 (includeChild 68 n02277 (includeChild 72 n02281 (includeChild 80 n02284 (includeChild 96 n02285 (noneLeft _))))))) (by decide +kernel)
theorem n02286 : Solved ⟨9,0x4128242112110a0907,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02289 : Solved ⟨11,0x48444228242112110a0907,0,0x1000100000000000000000000⟩ :=
  identify 83 0xdcefb436759a8210 0x4562310 (by decide +kernel)
theorem n02290 : Solved ⟨11,0x50444228242112110a0907,0,0x1000000000000000000000000⟩ :=
  identify 282 0xdcbefa4372169580 0x4325610 (by decide +kernel)
theorem n02291 : Solved ⟨11,0x60444228242112110a0907,0,0x0⟩ :=
  identify 54 0xedcfb347129a8650 0x4362501 (by decide +kernel)
theorem n02288 : Solved ⟨10,0x444228242112110a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x444228242112110a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n02289 (includeChild 80 n02290 (includeChild 96 n02291 (noneLeft _)))) (by decide +kernel)
theorem n02293 : Solved ⟨11,0x50484228242112110a0907,0,0x1000000000000000000000000⟩ :=
  identify 590 0xcbdfe6a349875120 0x2465301 (by decide +kernel)
theorem n02294 : Solved ⟨11,0x60484228242112110a0907,0,0x0⟩ :=
  identify 59 0xedcbf3469a871250 0x4263501 (by decide +kernel)
theorem n02292 : Solved ⟨10,0x484228242112110a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x484228242112110a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n02293 (includeChild 96 n02294 (noneLeft _))) (by decide +kernel)
theorem n02296 : Solved ⟨11,0x60504228242112110a0907,0,0x0⟩ :=
  identify 332 0xcbdef6712934a850 0x2346501 (by decide +kernel)
theorem n02295 : Solved ⟨10,0x504228242112110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504228242112110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02296 (noneLeft _)) (by decide +kernel)
theorem n02297 : Solved ⟨10,0x604228242112110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604228242112110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02287 : Solved ⟨9,0x4228242112110a0907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x4228242112110a0907,2,0x1000101100000000000000000⟩) (includeChild 68 n02288 (includeChild 72 n02292 (includeChild 80 n02295 (includeChild 96 n02297 (noneLeft _))))) (by decide +kernel)
theorem n02300 : Solved ⟨11,0x50484428242112110a0907,0,0x1000000000000000000000000⟩ :=
  identify 289 0xefbdc657a8942310 0x5614203 (by decide +kernel)
theorem n02301 : Solved ⟨11,0x60484428242112110a0907,0,0x0⟩ :=
  identify 558 0xedfcb4389a627150 0x4621350 (by decide +kernel)
theorem n02299 : Solved ⟨10,0x484428242112110a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x484428242112110a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n02300 (includeChild 96 n02301 (noneLeft _))) (by decide +kernel)
theorem n02303 : Solved ⟨11,0x60504428242112110a0907,0,0x0⟩ :=
  identify 288 0xdecfb27194386a50 0x3426150 (by decide +kernel)
theorem n02302 : Solved ⟨10,0x504428242112110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504428242112110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02303 (noneLeft _)) (by decide +kernel)
theorem n02304 : Solved ⟨10,0x604428242112110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604428242112110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02298 : Solved ⟨9,0x4428242112110a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4428242112110a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n02299 (includeChild 80 n02302 (includeChild 96 n02304 (noneLeft _)))) (by decide +kernel)
theorem n02307 : Solved ⟨11,0x60504828242112110a0907,0,0x0⟩ :=
  identify 727 0xdcfeb698a4327150 0x2641350 (by decide +kernel)
theorem n02306 : Solved ⟨10,0x504828242112110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504828242112110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02307 (noneLeft _)) (by decide +kernel)
theorem n02308 : Solved ⟨10,0x604828242112110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604828242112110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02305 : Solved ⟨9,0x4828242112110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4828242112110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02306 (includeChild 96 n02308 (noneLeft _))) (by decide +kernel)
theorem n02310 : Solved ⟨10,0x605028242112110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605028242112110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02309 : Solved ⟨9,0x5028242112110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5028242112110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02310 (noneLeft _)) (by decide +kernel)
theorem n02311 : Solved ⟨9,0x6028242112110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6028242112110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02269 : Solved ⟨8,0x28242112110a0907,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨8,0x28242112110a0907,3,0x1000101160001000000000000⟩) (includeChild 48 n02270 (includeChild 65 n02286 (includeChild 66 n02287 (includeChild 68 n02298 (includeChild 72 n02305 (includeChild 80 n02309 (includeChild 96 n02311 (noneLeft _)))))))) (by decide +kernel)
theorem n02312 : Solved ⟨8,0x30242112110a0907,3,0x1000101160000000000000000⟩ :=
  smaller 0x76521430 0x6534210 7 (by decide +kernel)
theorem n02313 : Solved ⟨8,0x41242112110a0907,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02316 : Solved ⟨10,0x484442242112110a0907,1,0x1000100000000000000000000⟩ :=
  smaller 0x6598734120 0x5643201 7 (by decide +kernel)
theorem n02317 : Solved ⟨10,0x504442242112110a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x9876521430 0x6534210 9 (by decide +kernel)
theorem n02318 : Solved ⟨10,0x604442242112110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604442242112110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02315 : Solved ⟨9,0x4442242112110a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4442242112110a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n02316 (includeChild 80 n02317 (includeChild 96 n02318 (noneLeft _)))) (by decide +kernel)
theorem n02321 : Solved ⟨11,0x60504842242112110a0907,0,0x0⟩ :=
  identify 584 0xcbedf6943821a570 0x2435610 (by decide +kernel)
theorem n02320 : Solved ⟨10,0x504842242112110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504842242112110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02321 (noneLeft _)) (by decide +kernel)
theorem n02322 : Solved ⟨10,0x604842242112110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604842242112110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02319 : Solved ⟨9,0x4842242112110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4842242112110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02320 (includeChild 96 n02322 (noneLeft _))) (by decide +kernel)
theorem n02323 : Solved ⟨9,0x5042242112110a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x876521430 0x6534210 8 (by decide +kernel)
theorem n02324 : Solved ⟨9,0x6042242112110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6042242112110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02314 : Solved ⟨8,0x42242112110a0907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42242112110a0907,3,0x1000101100000000000000000⟩) (includeChild 68 n02315 (includeChild 72 n02319 (includeChild 80 n02323 (includeChild 96 n02324 (noneLeft _))))) (by decide +kernel)
theorem n02328 : Solved ⟨11,0x60504844242112110a0907,0,0x0⟩ :=
  identify 275 0xedfcb4932816a570 0x4352160 (by decide +kernel)
theorem n02327 : Solved ⟨10,0x504844242112110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504844242112110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02328 (noneLeft _)) (by decide +kernel)
theorem n02329 : Solved ⟨10,0x604844242112110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604844242112110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02326 : Solved ⟨9,0x4844242112110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844242112110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02327 (includeChild 96 n02329 (noneLeft _))) (by decide +kernel)
theorem n02330 : Solved ⟨9,0x5044242112110a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x876521430 0x6534210 8 (by decide +kernel)
theorem n02331 : Solved ⟨9,0x6044242112110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6044242112110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02325 : Solved ⟨8,0x44242112110a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44242112110a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n02326 (includeChild 80 n02330 (includeChild 96 n02331 (noneLeft _)))) (by decide +kernel)
theorem n02334 : Solved ⟨10,0x605048242112110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048242112110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02333 : Solved ⟨9,0x5048242112110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048242112110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02334 (noneLeft _)) (by decide +kernel)
theorem n02335 : Solved ⟨9,0x6048242112110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048242112110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02332 : Solved ⟨8,0x48242112110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48242112110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02333 (includeChild 96 n02335 (noneLeft _))) (by decide +kernel)
theorem n02336 : Solved ⟨8,0x50242112110a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x76521430 0x6534210 7 (by decide +kernel)
theorem n02337 : Solved ⟨8,0x60242112110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60242112110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02268 : Solved ⟨7,0x242112110a0907,4,0x1000101160001010000000000⟩ :=
  fork (s:=⟨7,0x242112110a0907,4,0x1000101160001010000000000⟩) (includeChild 40 n02269 (includeChild 48 n02312 (includeChild 65 n02313 (includeChild 66 n02314 (includeChild 68 n02325 (includeChild 72 n02332 (includeChild 80 n02336 (includeChild 96 n02337 (noneLeft _))))))))) (by decide +kernel)
theorem n02340 : Solved ⟨9,0x4130282112110a0907,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02342 : Solved ⟨10,0x444230282112110a0907,1,0x1000101000000000000000000⟩ :=
  smaller 0x7659834120 0x5643201 6 (by decide +kernel)
theorem n02344 : Solved ⟨11,0x50484230282112110a0907,0,0x1000000000000000000000000⟩ :=
  identify 201 0xdcbef6759a821430 0x2563410 (by decide +kernel)
theorem n02345 : Solved ⟨11,0x60484230282112110a0907,0,0x0⟩ :=
  identify 191 0xdcbef7349a861250 0x2463501 (by decide +kernel)
theorem n02343 : Solved ⟨10,0x484230282112110a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x484230282112110a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n02344 (includeChild 96 n02345 (noneLeft _))) (by decide +kernel)
theorem n02346 : Solved ⟨10,0x504230282112110a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x9867521430 0x6534210 9 (by decide +kernel)
theorem n02347 : Solved ⟨10,0x604230282112110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604230282112110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02341 : Solved ⟨9,0x4230282112110a0907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x4230282112110a0907,2,0x1000101100000000000000000⟩) (includeChild 68 n02342 (includeChild 72 n02343 (includeChild 80 n02346 (includeChild 96 n02347 (noneLeft _))))) (by decide +kernel)
theorem n02350 : Solved ⟨11,0x50484430282112110a0907,0,0x1000000000000000000000000⟩ :=
  identify 867 0xdcefb8765a942310 0x2561430 (by decide +kernel)
theorem n02351 : Solved ⟨11,0x60484430282112110a0907,0,0x0⟩ :=
  identify 869 0xdcefb84739a26150 0x2461350 (by decide +kernel)
theorem n02349 : Solved ⟨10,0x484430282112110a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x484430282112110a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n02350 (includeChild 96 n02351 (noneLeft _))) (by decide +kernel)
theorem n02352 : Solved ⟨10,0x504430282112110a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x9867521430 0x6534210 9 (by decide +kernel)
theorem n02353 : Solved ⟨10,0x604430282112110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604430282112110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02348 : Solved ⟨9,0x4430282112110a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4430282112110a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n02349 (includeChild 80 n02352 (includeChild 96 n02353 (noneLeft _)))) (by decide +kernel)
theorem n02356 : Solved ⟨11,0x60504830282112110a0907,0,0x0⟩ :=
  identify 892 0xedcfba9842765310 0x2615430 (by decide +kernel)
theorem n02355 : Solved ⟨10,0x504830282112110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504830282112110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02356 (noneLeft _)) (by decide +kernel)
theorem n02357 : Solved ⟨10,0x604830282112110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604830282112110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02354 : Solved ⟨9,0x4830282112110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4830282112110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02355 (includeChild 96 n02357 (noneLeft _))) (by decide +kernel)
theorem n02358 : Solved ⟨9,0x5030282112110a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x867521430 0x6534210 8 (by decide +kernel)
theorem n02359 : Solved ⟨9,0x6030282112110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6030282112110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02339 : Solved ⟨8,0x30282112110a0907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x30282112110a0907,3,0x1000101160000000000000000⟩) (includeChild 65 n02340 (includeChild 66 n02341 (includeChild 68 n02348 (includeChild 72 n02354 (includeChild 80 n02358 (includeChild 96 n02359 (noneLeft _))))))) (by decide +kernel)
theorem n02360 : Solved ⟨8,0x41282112110a0907,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02362 : Solved ⟨9,0x4442282112110a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x658734120 0x5643201 6 (by decide +kernel)
theorem n02364 : Solved ⟨10,0x504842282112110a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x6598734120 0x5643201 7 (by decide +kernel)
theorem n02365 : Solved ⟨10,0x604842282112110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604842282112110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02363 : Solved ⟨9,0x4842282112110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4842282112110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02364 (includeChild 96 n02365 (noneLeft _))) (by decide +kernel)
theorem n02367 : Solved ⟨10,0x605042282112110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605042282112110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02366 : Solved ⟨9,0x5042282112110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5042282112110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02367 (noneLeft _)) (by decide +kernel)
theorem n02368 : Solved ⟨9,0x6042282112110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6042282112110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02361 : Solved ⟨8,0x42282112110a0907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42282112110a0907,3,0x1000101100000000000000000⟩) (includeChild 68 n02362 (includeChild 72 n02363 (includeChild 80 n02366 (includeChild 96 n02368 (noneLeft _))))) (by decide +kernel)
theorem n02372 : Solved ⟨11,0x60504844282112110a0907,0,0x0⟩ :=
  identify 711 0xdcfeb76a54932810 0x2541360 (by decide +kernel)
theorem n02371 : Solved ⟨10,0x504844282112110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504844282112110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02372 (noneLeft _)) (by decide +kernel)
theorem n02373 : Solved ⟨10,0x604844282112110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604844282112110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02370 : Solved ⟨9,0x4844282112110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844282112110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02371 (includeChild 96 n02373 (noneLeft _))) (by decide +kernel)
theorem n02375 : Solved ⟨10,0x605044282112110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605044282112110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02374 : Solved ⟨9,0x5044282112110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044282112110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02375 (noneLeft _)) (by decide +kernel)
theorem n02376 : Solved ⟨9,0x6044282112110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6044282112110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02369 : Solved ⟨8,0x44282112110a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44282112110a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n02370 (includeChild 80 n02374 (includeChild 96 n02376 (noneLeft _)))) (by decide +kernel)
theorem n02379 : Solved ⟨10,0x605048282112110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048282112110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02378 : Solved ⟨9,0x5048282112110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048282112110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02379 (noneLeft _)) (by decide +kernel)
theorem n02380 : Solved ⟨9,0x6048282112110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048282112110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02377 : Solved ⟨8,0x48282112110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48282112110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02378 (includeChild 96 n02380 (noneLeft _))) (by decide +kernel)
theorem n02382 : Solved ⟨9,0x6050282112110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050282112110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02381 : Solved ⟨8,0x50282112110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50282112110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02382 (noneLeft _)) (by decide +kernel)
theorem n02383 : Solved ⟨8,0x60282112110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60282112110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02338 : Solved ⟨7,0x282112110a0907,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x282112110a0907,4,0x1000101160001000000000000⟩) (includeChild 48 n02339 (includeChild 65 n02360 (includeChild 66 n02361 (includeChild 68 n02369 (includeChild 72 n02377 (includeChild 80 n02381 (includeChild 96 n02383 (noneLeft _)))))))) (by decide +kernel)
theorem n02384 : Solved ⟨7,0x302112110a0907,4,0x1000101160000000000000000⟩ :=
  smaller 0x6521430 0x6534210 6 (by decide +kernel)
theorem n02385 : Solved ⟨7,0x412112110a0907,4,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02387 : Solved ⟨8,0x44422112110a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x57634120 0x5643201 6 (by decide +kernel)
theorem n02388 : Solved ⟨8,0x48422112110a0907,3,0x1000100000000000000000000⟩ :=
  smaller 0x57634120 0x5643201 6 (by decide +kernel)
theorem n02389 : Solved ⟨8,0x50422112110a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x76521430 0x6534210 7 (by decide +kernel)
theorem n02390 : Solved ⟨8,0x60422112110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60422112110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02386 : Solved ⟨7,0x422112110a0907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x422112110a0907,4,0x1000101100000000000000000⟩) (includeChild 68 n02387 (includeChild 72 n02388 (includeChild 80 n02389 (includeChild 96 n02390 (noneLeft _))))) (by decide +kernel)
theorem n02394 : Solved ⟨10,0x605048442112110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048442112110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02393 : Solved ⟨9,0x5048442112110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048442112110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02394 (noneLeft _)) (by decide +kernel)
theorem n02395 : Solved ⟨9,0x6048442112110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048442112110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02392 : Solved ⟨8,0x48442112110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48442112110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02393 (includeChild 96 n02395 (noneLeft _))) (by decide +kernel)
theorem n02396 : Solved ⟨8,0x50442112110a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x76521430 0x6534210 7 (by decide +kernel)
theorem n02397 : Solved ⟨8,0x60442112110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60442112110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02391 : Solved ⟨7,0x442112110a0907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x442112110a0907,4,0x1000101000000000000000000⟩) (includeChild 72 n02392 (includeChild 80 n02396 (includeChild 96 n02397 (noneLeft _)))) (by decide +kernel)
theorem n02400 : Solved ⟨9,0x6050482112110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050482112110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02399 : Solved ⟨8,0x50482112110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50482112110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02400 (noneLeft _)) (by decide +kernel)
theorem n02401 : Solved ⟨8,0x60482112110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60482112110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02398 : Solved ⟨7,0x482112110a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x482112110a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n02399 (includeChild 96 n02401 (noneLeft _))) (by decide +kernel)
theorem n02402 : Solved ⟨7,0x502112110a0907,4,0x1000000000000000000000000⟩ :=
  smaller 0x6521430 0x6534210 6 (by decide +kernel)
theorem n02403 : Solved ⟨7,0x602112110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x602112110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02248 : Solved ⟨6,0x2112110a0907,5,0x1000101160001011400000000⟩ :=
  fork (s:=⟨6,0x2112110a0907,5,0x1000101160001011400000000⟩) (includeChild 34 n02249 (includeChild 36 n02268 (includeChild 40 n02338 (includeChild 48 n02384 (includeChild 65 n02385 (includeChild 66 n02386 (includeChild 68 n02391 (includeChild 72 n02398 (includeChild 80 n02402 (includeChild 96 n02403 (noneLeft _))))))))))) (by decide +kernel)
theorem n02404 : Solved ⟨6,0x2212110a0907,5,0x1000101160001011000000000⟩ :=
  smaller 0x534120 0x6543201 5 (by decide +kernel)
theorem n02408 : Solved ⟨9,0x4130282412110a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x765843210 0x5643210 5 (by decide +kernel)
theorem n02409 : Solved ⟨9,0x4230282412110a0907,2,0x1000101100000000000000000⟩ :=
  smaller 0x765843210 0x5643210 5 (by decide +kernel)
theorem n02412 : Solved ⟨11,0x50484430282412110a0907,0,0x1000000000000000000000000⟩ :=
  identify 276 0xfecbd8a957642310 0x6510243 (by decide +kernel)
theorem n02413 : Solved ⟨11,0x60484430282412110a0907,0,0x0⟩ :=
  identify 309 0xfecbd89a43721560 0x6410235 (by decide +kernel)
theorem n02411 : Solved ⟨10,0x484430282412110a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x484430282412110a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n02412 (includeChild 96 n02413 (noneLeft _))) (by decide +kernel)
theorem n02414 : Solved ⟨10,0x504430282412110a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x9867521430 0x6534210 9 (by decide +kernel)
theorem n02415 : Solved ⟨10,0x604430282412110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604430282412110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02410 : Solved ⟨9,0x4430282412110a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4430282412110a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n02411 (includeChild 80 n02414 (includeChild 96 n02415 (noneLeft _)))) (by decide +kernel)
theorem n02418 : Solved ⟨11,0x60504830282412110a0907,0,0x0⟩ :=
  identify 931 0xedfcb598a4231760 0x2610435 (by decide +kernel)
theorem n02417 : Solved ⟨10,0x504830282412110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504830282412110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02418 (noneLeft _)) (by decide +kernel)
theorem n02419 : Solved ⟨10,0x604830282412110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604830282412110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02416 : Solved ⟨9,0x4830282412110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4830282412110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02417 (includeChild 96 n02419 (noneLeft _))) (by decide +kernel)
theorem n02420 : Solved ⟨9,0x5030282412110a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x867521430 0x6534210 8 (by decide +kernel)
theorem n02421 : Solved ⟨9,0x6030282412110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6030282412110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02407 : Solved ⟨8,0x30282412110a0907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x30282412110a0907,3,0x1000101160000000000000000⟩) (includeChild 65 n02408 (includeChild 66 n02409 (includeChild 68 n02410 (includeChild 72 n02416 (includeChild 80 n02420 (includeChild 96 n02421 (noneLeft _))))))) (by decide +kernel)
theorem n02422 : Solved ⟨8,0x41282412110a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n02423 : Solved ⟨8,0x42282412110a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n02426 : Solved ⟨10,0x504844282412110a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x6598743210 0x5643210 7 (by decide +kernel)
theorem n02427 : Solved ⟨10,0x604844282412110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604844282412110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02425 : Solved ⟨9,0x4844282412110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844282412110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02426 (includeChild 96 n02427 (noneLeft _))) (by decide +kernel)
theorem n02429 : Solved ⟨10,0x605044282412110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605044282412110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02428 : Solved ⟨9,0x5044282412110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044282412110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02429 (noneLeft _)) (by decide +kernel)
theorem n02430 : Solved ⟨9,0x6044282412110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6044282412110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02424 : Solved ⟨8,0x44282412110a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44282412110a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n02425 (includeChild 80 n02428 (includeChild 96 n02430 (noneLeft _)))) (by decide +kernel)
theorem n02433 : Solved ⟨10,0x605048282412110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048282412110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02432 : Solved ⟨9,0x5048282412110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048282412110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02433 (noneLeft _)) (by decide +kernel)
theorem n02434 : Solved ⟨9,0x6048282412110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048282412110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02431 : Solved ⟨8,0x48282412110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48282412110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02432 (includeChild 96 n02434 (noneLeft _))) (by decide +kernel)
theorem n02436 : Solved ⟨9,0x6050282412110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050282412110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02435 : Solved ⟨8,0x50282412110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50282412110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02436 (noneLeft _)) (by decide +kernel)
theorem n02437 : Solved ⟨8,0x60282412110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60282412110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02406 : Solved ⟨7,0x282412110a0907,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x282412110a0907,4,0x1000101160001000000000000⟩) (includeChild 48 n02407 (includeChild 65 n02422 (includeChild 66 n02423 (includeChild 68 n02424 (includeChild 72 n02431 (includeChild 80 n02435 (includeChild 96 n02437 (noneLeft _)))))))) (by decide +kernel)
theorem n02438 : Solved ⟨7,0x302412110a0907,4,0x1000101160000000000000000⟩ :=
  smaller 0x6521430 0x6534210 6 (by decide +kernel)
theorem n02439 : Solved ⟨7,0x412412110a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n02440 : Solved ⟨7,0x422412110a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n02442 : Solved ⟨8,0x48442412110a0907,3,0x1000100000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n02443 : Solved ⟨8,0x50442412110a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n02444 : Solved ⟨8,0x60442412110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60442412110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02441 : Solved ⟨7,0x442412110a0907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x442412110a0907,4,0x1000101000000000000000000⟩) (includeChild 72 n02442 (includeChild 80 n02443 (includeChild 96 n02444 (noneLeft _)))) (by decide +kernel)
theorem n02447 : Solved ⟨9,0x6050482412110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050482412110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02446 : Solved ⟨8,0x50482412110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50482412110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02447 (noneLeft _)) (by decide +kernel)
theorem n02448 : Solved ⟨8,0x60482412110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60482412110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02445 : Solved ⟨7,0x482412110a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x482412110a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n02446 (includeChild 96 n02448 (noneLeft _))) (by decide +kernel)
theorem n02449 : Solved ⟨7,0x502412110a0907,4,0x1000000000000000000000000⟩ :=
  smaller 0x6521430 0x6534210 6 (by decide +kernel)
theorem n02450 : Solved ⟨7,0x602412110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x602412110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02405 : Solved ⟨6,0x2412110a0907,5,0x1000101160001010000000000⟩ :=
  fork (s:=⟨6,0x2412110a0907,5,0x1000101160001010000000000⟩) (includeChild 40 n02406 (includeChild 48 n02438 (includeChild 65 n02439 (includeChild 66 n02440 (includeChild 68 n02441 (includeChild 72 n02445 (includeChild 80 n02449 (includeChild 96 n02450 (noneLeft _))))))))) (by decide +kernel)
theorem n02453 : Solved ⟨8,0x41302812110a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n02454 : Solved ⟨8,0x42302812110a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n02455 : Solved ⟨8,0x44302812110a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n02458 : Solved ⟨10,0x605048302812110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048302812110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02457 : Solved ⟨9,0x5048302812110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048302812110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02458 (noneLeft _)) (by decide +kernel)
theorem n02459 : Solved ⟨9,0x6048302812110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048302812110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02456 : Solved ⟨8,0x48302812110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48302812110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02457 (includeChild 96 n02459 (noneLeft _))) (by decide +kernel)
theorem n02460 : Solved ⟨8,0x50302812110a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x75621430 0x6534210 7 (by decide +kernel)
theorem n02461 : Solved ⟨8,0x60302812110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60302812110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02452 : Solved ⟨7,0x302812110a0907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x302812110a0907,4,0x1000101160000000000000000⟩) (includeChild 65 n02453 (includeChild 66 n02454 (includeChild 68 n02455 (includeChild 72 n02456 (includeChild 80 n02460 (includeChild 96 n02461 (noneLeft _))))))) (by decide +kernel)
theorem n02462 : Solved ⟨7,0x412812110a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n02463 : Solved ⟨7,0x422812110a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n02464 : Solved ⟨7,0x442812110a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n02466 : Solved ⟨8,0x50482812110a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n02467 : Solved ⟨8,0x60482812110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60482812110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02465 : Solved ⟨7,0x482812110a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x482812110a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n02466 (includeChild 96 n02467 (noneLeft _))) (by decide +kernel)
theorem n02469 : Solved ⟨8,0x60502812110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60502812110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02468 : Solved ⟨7,0x502812110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x502812110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n02469 (noneLeft _)) (by decide +kernel)
theorem n02470 : Solved ⟨7,0x602812110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x602812110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02451 : Solved ⟨6,0x2812110a0907,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x2812110a0907,5,0x1000101160001000000000000⟩) (includeChild 48 n02452 (includeChild 65 n02462 (includeChild 66 n02463 (includeChild 68 n02464 (includeChild 72 n02465 (includeChild 80 n02468 (includeChild 96 n02470 (noneLeft _)))))))) (by decide +kernel)
theorem n02471 : Solved ⟨6,0x3012110a0907,5,0x1000101160000000000000000⟩ :=
  smaller 0x521430 0x6534210 5 (by decide +kernel)
theorem n02472 : Solved ⟨6,0x4112110a0907,5,0x1000101140000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02473 : Solved ⟨6,0x4212110a0907,5,0x1000101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02474 : Solved ⟨6,0x4412110a0907,5,0x1000101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02475 : Solved ⟨6,0x4812110a0907,5,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02476 : Solved ⟨6,0x5012110a0907,5,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02477 : Solved ⟨6,0x6012110a0907,5,0x0⟩ :=
  fork (s:=⟨6,0x6012110a0907,5,0x0⟩) (noneLeft _) (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n02481 : Solved ⟨8,0x22211814110a0907,3,0x1000101160001011000000000⟩ :=
  smaller 0x54376210 0x6453210 4 (by decide +kernel)
theorem n02482 : Solved ⟨8,0x24211814110a0907,3,0x1000101160001010000000000⟩ :=
  smaller 0x76521430 0x6534120 7 (by decide +kernel)
theorem n02485 : Solved ⟨10,0x413028211814110a0907,1,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02487 : Solved ⟨11,0x44423028211814110a0907,0,0x1000101000000000000000000⟩ :=
  identify 864 0xfedcba9786425130 0x6521340 (by decide +kernel)
theorem n02488 : Solved ⟨11,0x48423028211814110a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02489 : Solved ⟨11,0x50423028211814110a0907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02490 : Solved ⟨11,0x60423028211814110a0907,0,0x0⟩ :=
  identify 862 0xfedcb9a425173860 0x6213405 (by decide +kernel)
theorem n02486 : Solved ⟨10,0x423028211814110a0907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨10,0x423028211814110a0907,1,0x1000101100000000000000000⟩) (includeChild 68 n02487 (includeChild 72 n02488 (includeChild 80 n02489 (includeChild 96 n02490 (noneLeft _))))) (by decide +kernel)
theorem n02491 : Solved ⟨10,0x443028211814110a0907,1,0x1000101000000000000000000⟩ :=
  smaller 0x9786521430 0x6534120 9 (by decide +kernel)
theorem n02492 : Solved ⟨10,0x483028211814110a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02493 : Solved ⟨10,0x503028211814110a0907,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02494 : Solved ⟨10,0x603028211814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x603028211814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02484 : Solved ⟨9,0x3028211814110a0907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x3028211814110a0907,2,0x1000101160000000000000000⟩) (includeChild 65 n02485 (includeChild 66 n02486 (includeChild 68 n02491 (includeChild 72 n02492 (includeChild 80 n02493 (includeChild 96 n02494 (noneLeft _))))))) (by decide +kernel)
theorem n02495 : Solved ⟨9,0x4128211814110a0907,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02498 : Solved ⟨11,0x48444228211814110a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02499 : Solved ⟨11,0x50444228211814110a0907,0,0x1000000000000000000000000⟩ :=
  identify 147 0xedfbc7689a245310 0x5612430 (by decide +kernel)
theorem n02500 : Solved ⟨11,0x60444228211814110a0907,0,0x0⟩ :=
  identify 285 0xdebfc453a7682910 0x4516230 (by decide +kernel)
theorem n02497 : Solved ⟨10,0x444228211814110a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x444228211814110a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n02498 (includeChild 80 n02499 (includeChild 96 n02500 (noneLeft _)))) (by decide +kernel)
theorem n02501 : Solved ⟨10,0x484228211814110a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02503 : Solved ⟨11,0x60504228211814110a0907,0,0x0⟩ :=
  identify 725 0xdcefb4a768925130 0x2561340 (by decide +kernel)
theorem n02502 : Solved ⟨10,0x504228211814110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504228211814110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02503 (noneLeft _)) (by decide +kernel)
theorem n02504 : Solved ⟨10,0x604228211814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604228211814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02496 : Solved ⟨9,0x4228211814110a0907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x4228211814110a0907,2,0x1000101100000000000000000⟩) (includeChild 68 n02497 (includeChild 72 n02501 (includeChild 80 n02502 (includeChild 96 n02504 (noneLeft _))))) (by decide +kernel)
theorem n02506 : Solved ⟨10,0x484428211814110a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02508 : Solved ⟨11,0x60504428211814110a0907,0,0x0⟩ :=
  identify 722 0xcbefd2a768945310 0x1562430 (by decide +kernel)
theorem n02507 : Solved ⟨10,0x504428211814110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504428211814110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02508 (noneLeft _)) (by decide +kernel)
theorem n02509 : Solved ⟨10,0x604428211814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604428211814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02505 : Solved ⟨9,0x4428211814110a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4428211814110a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n02506 (includeChild 80 n02507 (includeChild 96 n02509 (noneLeft _)))) (by decide +kernel)
theorem n02510 : Solved ⟨9,0x4828211814110a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02512 : Solved ⟨10,0x605028211814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605028211814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02511 : Solved ⟨9,0x5028211814110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5028211814110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02512 (noneLeft _)) (by decide +kernel)
theorem n02513 : Solved ⟨9,0x6028211814110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6028211814110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02483 : Solved ⟨8,0x28211814110a0907,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨8,0x28211814110a0907,3,0x1000101160001000000000000⟩) (includeChild 48 n02484 (includeChild 65 n02495 (includeChild 66 n02496 (includeChild 68 n02505 (includeChild 72 n02510 (includeChild 80 n02511 (includeChild 96 n02513 (noneLeft _)))))))) (by decide +kernel)
theorem n02514 : Solved ⟨8,0x30211814110a0907,3,0x1000101160000000000000000⟩ :=
  smaller 0x76521430 0x6534120 7 (by decide +kernel)
theorem n02515 : Solved ⟨8,0x41211814110a0907,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02519 : Solved ⟨11,0x50484442211814110a0907,0,0x1000000000000000000000000⟩ :=
  identify 36 0xfedcb64827591a30 0x5213460 (by decide +kernel)
theorem n02520 : Solved ⟨11,0x60484442211814110a0907,0,0x0⟩ :=
  identify 90 0xfedbca6453278910 0x5412360 (by decide +kernel)
theorem n02518 : Solved ⟨10,0x484442211814110a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x484442211814110a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n02519 (includeChild 96 n02520 (noneLeft _))) (by decide +kernel)
theorem n02521 : Solved ⟨10,0x504442211814110a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x9786521430 0x6534120 9 (by decide +kernel)
theorem n02522 : Solved ⟨10,0x604442211814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604442211814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02517 : Solved ⟨9,0x4442211814110a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4442211814110a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n02518 (includeChild 80 n02521 (includeChild 96 n02522 (noneLeft _)))) (by decide +kernel)
theorem n02525 : Solved ⟨11,0x60504842211814110a0907,0,0x0⟩ :=
  identify 162 0xfedcba6427581930 0x5213460 (by decide +kernel)
theorem n02524 : Solved ⟨10,0x504842211814110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504842211814110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02525 (noneLeft _)) (by decide +kernel)
theorem n02526 : Solved ⟨10,0x604842211814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604842211814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02523 : Solved ⟨9,0x4842211814110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4842211814110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02524 (includeChild 96 n02526 (noneLeft _))) (by decide +kernel)
theorem n02528 : Solved ⟨10,0x605042211814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605042211814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02527 : Solved ⟨9,0x5042211814110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5042211814110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02528 (noneLeft _)) (by decide +kernel)
theorem n02529 : Solved ⟨9,0x6042211814110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6042211814110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02516 : Solved ⟨8,0x42211814110a0907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42211814110a0907,3,0x1000101100000000000000000⟩) (includeChild 68 n02517 (includeChild 72 n02523 (includeChild 80 n02527 (includeChild 96 n02529 (noneLeft _))))) (by decide +kernel)
theorem n02530 : Solved ⟨8,0x44211814110a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x76521430 0x6534120 7 (by decide +kernel)
theorem n02533 : Solved ⟨10,0x605048211814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048211814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02532 : Solved ⟨9,0x5048211814110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048211814110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02533 (noneLeft _)) (by decide +kernel)
theorem n02534 : Solved ⟨9,0x6048211814110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048211814110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02531 : Solved ⟨8,0x48211814110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48211814110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02532 (includeChild 96 n02534 (noneLeft _))) (by decide +kernel)
theorem n02535 : Solved ⟨8,0x50211814110a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x76521430 0x6534120 7 (by decide +kernel)
theorem n02536 : Solved ⟨8,0x60211814110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60211814110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02480 : Solved ⟨7,0x211814110a0907,4,0x1000101160001011400000000⟩ :=
  fork (s:=⟨7,0x211814110a0907,4,0x1000101160001011400000000⟩) (includeChild 34 n02481 (includeChild 36 n02482 (includeChild 40 n02483 (includeChild 48 n02514 (includeChild 65 n02515 (includeChild 66 n02516 (includeChild 68 n02530 (includeChild 72 n02531 (includeChild 80 n02535 (includeChild 96 n02536 (noneLeft _))))))))))) (by decide +kernel)
theorem n02541 : Solved ⟨11,0x41302824221814110a0907,0,0x1000101140000000000000000⟩ :=
  smaller 0x9876a543210 0x5643210 6 (by decide +kernel)
theorem n02542 : Solved ⟨11,0x42302824221814110a0907,0,0x1000101100000000000000000⟩ :=
  smaller 0xa9543876120 0x6453201 10 (by decide +kernel)
theorem n02543 : Solved ⟨11,0x44302824221814110a0907,0,0x1000101000000000000000000⟩ :=
  smaller 0xa8967521430 0x6534120 10 (by decide +kernel)
theorem n02544 : Solved ⟨11,0x48302824221814110a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02545 : Solved ⟨11,0x50302824221814110a0907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02546 : Solved ⟨11,0x60302824221814110a0907,0,0x0⟩ :=
  overfull 5 (by decide +kernel)
theorem n02540 : Solved ⟨10,0x302824221814110a0907,1,0x1000101160000000000000000⟩ :=
  fork (s:=⟨10,0x302824221814110a0907,1,0x1000101160000000000000000⟩) (includeChild 65 n02541 (includeChild 66 n02542 (includeChild 68 n02543 (includeChild 72 n02544 (includeChild 80 n02545 (includeChild 96 n02546 (noneLeft _))))))) (by decide +kernel)
theorem n02547 : Solved ⟨10,0x412824221814110a0907,1,0x1000101140000000000000000⟩ :=
  smaller 0x8769543210 0x5643210 6 (by decide +kernel)
theorem n02548 : Solved ⟨10,0x422824221814110a0907,1,0x1000101100000000000000000⟩ :=
  smaller 0x9543876120 0x6453201 9 (by decide +kernel)
theorem n02550 : Solved ⟨11,0x48442824221814110a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02551 : Solved ⟨11,0x50442824221814110a0907,0,0x1000000000000000000000000⟩ :=
  identify 91 0xfedbca9687132540 0x6501342 (by decide +kernel)
theorem n02552 : Solved ⟨11,0x60442824221814110a0907,0,0x0⟩ :=
  smaller 0xa9543876120 0x6453201 10 (by decide +kernel)
theorem n02549 : Solved ⟨10,0x442824221814110a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x442824221814110a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n02550 (includeChild 80 n02551 (includeChild 96 n02552 (noneLeft _)))) (by decide +kernel)
theorem n02553 : Solved ⟨10,0x482824221814110a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02555 : Solved ⟨11,0x60502824221814110a0907,0,0x0⟩ :=
  identify 181 0xfedcb9a472613580 0x6210345 (by decide +kernel)
theorem n02554 : Solved ⟨10,0x502824221814110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x502824221814110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02555 (noneLeft _)) (by decide +kernel)
theorem n02556 : Solved ⟨10,0x602824221814110a0907,1,0x0⟩ :=
  smaller 0x9543876120 0x6453201 9 (by decide +kernel)
theorem n02539 : Solved ⟨9,0x2824221814110a0907,2,0x1000101160001000000000000⟩ :=
  fork (s:=⟨9,0x2824221814110a0907,2,0x1000101160001000000000000⟩) (includeChild 48 n02540 (includeChild 65 n02547 (includeChild 66 n02548 (includeChild 68 n02549 (includeChild 72 n02553 (includeChild 80 n02554 (includeChild 96 n02556 (noneLeft _)))))))) (by decide +kernel)
theorem n02557 : Solved ⟨9,0x3024221814110a0907,2,0x1000101160000000000000000⟩ :=
  smaller 0x867521430 0x6534120 8 (by decide +kernel)
theorem n02558 : Solved ⟨9,0x4124221814110a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n02560 : Solved ⟨10,0x444224221814110a0907,1,0x1000101000000000000000000⟩ :=
  smaller 0x5341289670 0x4365012 4 (by decide +kernel)
theorem n02562 : Solved ⟨11,0x50484224221814110a0907,0,0x1000000000000000000000000⟩ :=
  identify 544 0xedfbc769a8134520 0x5602341 (by decide +kernel)
theorem n02563 : Solved ⟨11,0x60484224221814110a0907,0,0x0⟩ :=
  identify 307 0xfdbcea8934517620 0x6402513 (by decide +kernel)
theorem n02561 : Solved ⟨10,0x484224221814110a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x484224221814110a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n02562 (includeChild 96 n02563 (noneLeft _))) (by decide +kernel)
theorem n02565 : Solved ⟨11,0x60504224221814110a0907,0,0x0⟩ :=
  identify 284 0xdfceb152a9874630 0x3625041 (by decide +kernel)
theorem n02564 : Solved ⟨10,0x504224221814110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504224221814110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02565 (noneLeft _)) (by decide +kernel)
theorem n02566 : Solved ⟨10,0x604224221814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604224221814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02559 : Solved ⟨9,0x4224221814110a0907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x4224221814110a0907,2,0x1000101100000000000000000⟩) (includeChild 68 n02560 (includeChild 72 n02561 (includeChild 80 n02564 (includeChild 96 n02566 (noneLeft _))))) (by decide +kernel)
theorem n02567 : Solved ⟨9,0x4424221814110a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x867521430 0x6534120 8 (by decide +kernel)
theorem n02570 : Solved ⟨11,0x60504824221814110a0907,0,0x0⟩ :=
  identify 328 0xfbdcea8913746250 0x6021534 (by decide +kernel)
theorem n02569 : Solved ⟨10,0x504824221814110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504824221814110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02570 (noneLeft _)) (by decide +kernel)
theorem n02571 : Solved ⟨10,0x604824221814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604824221814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02568 : Solved ⟨9,0x4824221814110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4824221814110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02569 (includeChild 96 n02571 (noneLeft _))) (by decide +kernel)
theorem n02572 : Solved ⟨9,0x5024221814110a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x867521430 0x6534120 8 (by decide +kernel)
theorem n02573 : Solved ⟨9,0x6024221814110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6024221814110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02538 : Solved ⟨8,0x24221814110a0907,3,0x1000101160001010000000000⟩ :=
  fork (s:=⟨8,0x24221814110a0907,3,0x1000101160001010000000000⟩) (includeChild 40 n02539 (includeChild 48 n02557 (includeChild 65 n02558 (includeChild 66 n02559 (includeChild 68 n02567 (includeChild 72 n02568 (includeChild 80 n02572 (includeChild 96 n02573 (noneLeft _))))))))) (by decide +kernel)
theorem n02576 : Solved ⟨10,0x413028221814110a0907,1,0x1000101140000000000000000⟩ :=
  smaller 0x8769543210 0x5643210 6 (by decide +kernel)
theorem n02578 : Solved ⟨11,0x44423028221814110a0907,0,0x1000101000000000000000000⟩ :=
  smaller 0x876a9543210 0x5643210 7 (by decide +kernel)
theorem n02579 : Solved ⟨11,0x48423028221814110a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02580 : Solved ⟨11,0x50423028221814110a0907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02581 : Solved ⟨11,0x60423028221814110a0907,0,0x0⟩ :=
  identify 163 0xfedcba9413572860 0x6203451 (by decide +kernel)
theorem n02577 : Solved ⟨10,0x423028221814110a0907,1,0x1000101100000000000000000⟩ :=
  fork (s:=⟨10,0x423028221814110a0907,1,0x1000101100000000000000000⟩) (includeChild 68 n02578 (includeChild 72 n02579 (includeChild 80 n02580 (includeChild 96 n02581 (noneLeft _))))) (by decide +kernel)
theorem n02583 : Solved ⟨11,0x48443028221814110a0907,0,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02584 : Solved ⟨11,0x50443028221814110a0907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02585 : Solved ⟨11,0x60443028221814110a0907,0,0x0⟩ :=
  identify 575 0xfecbd9a263145870 0x6102435 (by decide +kernel)
theorem n02582 : Solved ⟨10,0x443028221814110a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x443028221814110a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n02583 (includeChild 80 n02584 (includeChild 96 n02585 (noneLeft _)))) (by decide +kernel)
theorem n02586 : Solved ⟨10,0x483028221814110a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02587 : Solved ⟨10,0x503028221814110a0907,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02588 : Solved ⟨10,0x603028221814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x603028221814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02575 : Solved ⟨9,0x3028221814110a0907,2,0x1000101160000000000000000⟩ :=
  fork (s:=⟨9,0x3028221814110a0907,2,0x1000101160000000000000000⟩) (includeChild 65 n02576 (includeChild 66 n02577 (includeChild 68 n02582 (includeChild 72 n02586 (includeChild 80 n02587 (includeChild 96 n02588 (noneLeft _))))))) (by decide +kernel)
theorem n02589 : Solved ⟨9,0x4128221814110a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n02591 : Solved ⟨10,0x444228221814110a0907,1,0x1000101000000000000000000⟩ :=
  smaller 0x7698543210 0x5643210 7 (by decide +kernel)
theorem n02592 : Solved ⟨10,0x484228221814110a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02594 : Solved ⟨11,0x60504228221814110a0907,0,0x0⟩ :=
  identify 721 0xdcfeb4a987613520 0x2650341 (by decide +kernel)
theorem n02593 : Solved ⟨10,0x504228221814110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504228221814110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02594 (noneLeft _)) (by decide +kernel)
theorem n02595 : Solved ⟨10,0x604228221814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604228221814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02590 : Solved ⟨9,0x4228221814110a0907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x4228221814110a0907,2,0x1000101100000000000000000⟩) (includeChild 68 n02591 (includeChild 72 n02592 (includeChild 80 n02593 (includeChild 96 n02595 (noneLeft _))))) (by decide +kernel)
theorem n02597 : Solved ⟨10,0x484428221814110a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02599 : Solved ⟨11,0x60504428221814110a0907,0,0x0⟩ :=
  identify 608 0xebdfca6731849250 0x5026143 (by decide +kernel)
theorem n02598 : Solved ⟨10,0x504428221814110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504428221814110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02599 (noneLeft _)) (by decide +kernel)
theorem n02600 : Solved ⟨10,0x604428221814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604428221814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02596 : Solved ⟨9,0x4428221814110a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4428221814110a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n02597 (includeChild 80 n02598 (includeChild 96 n02600 (noneLeft _)))) (by decide +kernel)
theorem n02601 : Solved ⟨9,0x4828221814110a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02603 : Solved ⟨10,0x605028221814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605028221814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02602 : Solved ⟨9,0x5028221814110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5028221814110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02603 (noneLeft _)) (by decide +kernel)
theorem n02604 : Solved ⟨9,0x6028221814110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6028221814110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02574 : Solved ⟨8,0x28221814110a0907,3,0x1000101160001000000000000⟩ :=
  fork (s:=⟨8,0x28221814110a0907,3,0x1000101160001000000000000⟩) (includeChild 48 n02575 (includeChild 65 n02589 (includeChild 66 n02590 (includeChild 68 n02596 (includeChild 72 n02601 (includeChild 80 n02602 (includeChild 96 n02604 (noneLeft _)))))))) (by decide +kernel)
theorem n02606 : Solved ⟨9,0x4130221814110a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n02608 : Solved ⟨10,0x444230221814110a0907,1,0x1000101000000000000000000⟩ :=
  smaller 0x7698543210 0x5643210 7 (by decide +kernel)
theorem n02609 : Solved ⟨10,0x484230221814110a0907,1,0x1000100000000000000000000⟩ :=
  smaller 0x7698543210 0x5643210 7 (by decide +kernel)
theorem n02610 : Solved ⟨10,0x504230221814110a0907,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02611 : Solved ⟨10,0x604230221814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604230221814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02607 : Solved ⟨9,0x4230221814110a0907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x4230221814110a0907,2,0x1000101100000000000000000⟩) (includeChild 68 n02608 (includeChild 72 n02609 (includeChild 80 n02610 (includeChild 96 n02611 (noneLeft _))))) (by decide +kernel)
theorem n02614 : Solved ⟨11,0x50484430221814110a0907,0,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02615 : Solved ⟨11,0x60484430221814110a0907,0,0x0⟩ :=
  identify 606 0xebdfca6713849250 0x5026134 (by decide +kernel)
theorem n02613 : Solved ⟨10,0x484430221814110a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x484430221814110a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n02614 (includeChild 96 n02615 (noneLeft _))) (by decide +kernel)
theorem n02616 : Solved ⟨10,0x504430221814110a0907,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02617 : Solved ⟨10,0x604430221814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604430221814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02612 : Solved ⟨9,0x4430221814110a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4430221814110a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n02613 (includeChild 80 n02616 (includeChild 96 n02617 (noneLeft _)))) (by decide +kernel)
theorem n02619 : Solved ⟨10,0x504830221814110a0907,1,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02620 : Solved ⟨10,0x604830221814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604830221814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02618 : Solved ⟨9,0x4830221814110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4830221814110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02619 (includeChild 96 n02620 (noneLeft _))) (by decide +kernel)
theorem n02621 : Solved ⟨9,0x5030221814110a0907,2,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02622 : Solved ⟨9,0x6030221814110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6030221814110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02605 : Solved ⟨8,0x30221814110a0907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x30221814110a0907,3,0x1000101160000000000000000⟩) (includeChild 65 n02606 (includeChild 66 n02607 (includeChild 68 n02612 (includeChild 72 n02618 (includeChild 80 n02621 (includeChild 96 n02622 (noneLeft _))))))) (by decide +kernel)
theorem n02623 : Solved ⟨8,0x41221814110a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n02625 : Solved ⟨9,0x4442221814110a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n02626 : Solved ⟨9,0x4842221814110a0907,2,0x1000100000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n02627 : Solved ⟨9,0x5042221814110a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x687543210 0x5643210 7 (by decide +kernel)
theorem n02628 : Solved ⟨9,0x6042221814110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6042221814110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02624 : Solved ⟨8,0x42221814110a0907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42221814110a0907,3,0x1000101100000000000000000⟩) (includeChild 68 n02625 (includeChild 72 n02626 (includeChild 80 n02627 (includeChild 96 n02628 (noneLeft _))))) (by decide +kernel)
theorem n02630 : Solved ⟨9,0x4844221814110a0907,2,0x1000100000000000000000000⟩ :=
  smaller 0x687521430 0x5634120 7 (by decide +kernel)
theorem n02631 : Solved ⟨9,0x5044221814110a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x687521430 0x5634120 7 (by decide +kernel)
theorem n02632 : Solved ⟨9,0x6044221814110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6044221814110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02629 : Solved ⟨8,0x44221814110a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44221814110a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n02630 (includeChild 80 n02631 (includeChild 96 n02632 (noneLeft _)))) (by decide +kernel)
theorem n02635 : Solved ⟨10,0x605048221814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048221814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02634 : Solved ⟨9,0x5048221814110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048221814110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02635 (noneLeft _)) (by decide +kernel)
theorem n02636 : Solved ⟨9,0x6048221814110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048221814110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02633 : Solved ⟨8,0x48221814110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48221814110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02634 (includeChild 96 n02636 (noneLeft _))) (by decide +kernel)
theorem n02638 : Solved ⟨9,0x6050221814110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050221814110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02637 : Solved ⟨8,0x50221814110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50221814110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02638 (noneLeft _)) (by decide +kernel)
theorem n02639 : Solved ⟨8,0x60221814110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60221814110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02537 : Solved ⟨7,0x221814110a0907,4,0x1000101160001011000000000⟩ :=
  fork (s:=⟨7,0x221814110a0907,4,0x1000101160001011000000000⟩) (includeChild 36 n02538 (includeChild 40 n02574 (includeChild 48 n02605 (includeChild 65 n02623 (includeChild 66 n02624 (includeChild 68 n02629 (includeChild 72 n02633 (includeChild 80 n02637 (includeChild 96 n02639 (noneLeft _)))))))))) (by decide +kernel)
theorem n02640 : Solved ⟨7,0x241814110a0907,4,0x1000101160001010000000000⟩ :=
  smaller 0x6521430 0x6534120 6 (by decide +kernel)
theorem n02643 : Solved ⟨9,0x4130281814110a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n02644 : Solved ⟨9,0x4230281814110a0907,2,0x1000101100000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n02645 : Solved ⟨9,0x4430281814110a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x768543210 0x5643210 6 (by decide +kernel)
theorem n02646 : Solved ⟨9,0x4830281814110a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02647 : Solved ⟨9,0x5030281814110a0907,2,0x1000000000000000000000000⟩ :=
  overfull 4 (by decide +kernel)
theorem n02648 : Solved ⟨9,0x6030281814110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6030281814110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02642 : Solved ⟨8,0x30281814110a0907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x30281814110a0907,3,0x1000101160000000000000000⟩) (includeChild 65 n02643 (includeChild 66 n02644 (includeChild 68 n02645 (includeChild 72 n02646 (includeChild 80 n02647 (includeChild 96 n02648 (noneLeft _))))))) (by decide +kernel)
theorem n02649 : Solved ⟨8,0x41281814110a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n02650 : Solved ⟨8,0x42281814110a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n02651 : Solved ⟨8,0x44281814110a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x67543210 0x5643210 6 (by decide +kernel)
theorem n02652 : Solved ⟨8,0x48281814110a0907,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02654 : Solved ⟨9,0x6050281814110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050281814110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02653 : Solved ⟨8,0x50281814110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50281814110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02654 (noneLeft _)) (by decide +kernel)
theorem n02655 : Solved ⟨8,0x60281814110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60281814110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02641 : Solved ⟨7,0x281814110a0907,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x281814110a0907,4,0x1000101160001000000000000⟩) (includeChild 48 n02642 (includeChild 65 n02649 (includeChild 66 n02650 (includeChild 68 n02651 (includeChild 72 n02652 (includeChild 80 n02653 (includeChild 96 n02655 (noneLeft _)))))))) (by decide +kernel)
theorem n02656 : Solved ⟨7,0x301814110a0907,4,0x1000101160000000000000000⟩ :=
  smaller 0x6521430 0x6534120 6 (by decide +kernel)
theorem n02657 : Solved ⟨7,0x411814110a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n02658 : Solved ⟨7,0x421814110a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n02659 : Solved ⟨7,0x441814110a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n02660 : Solved ⟨7,0x481814110a0907,4,0x1000100000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n02661 : Solved ⟨7,0x501814110a0907,4,0x1000000000000000000000000⟩ :=
  smaller 0x6543210 0x5643210 6 (by decide +kernel)
theorem n02662 : Solved ⟨7,0x601814110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x601814110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02479 : Solved ⟨6,0x1814110a0907,5,0x1000101160001011600000000⟩ :=
  fork (s:=⟨6,0x1814110a0907,5,0x1000101160001011600000000⟩) (includeChild 33 n02480 (includeChild 34 n02537 (includeChild 36 n02640 (includeChild 40 n02641 (includeChild 48 n02656 (includeChild 65 n02657 (includeChild 66 n02658 (includeChild 68 n02659 (includeChild 72 n02660 (includeChild 80 n02661 (includeChild 96 n02662 (noneLeft _)))))))))))) (by decide +kernel)
theorem n02664 : Solved ⟨7,0x222114110a0907,4,0x1000101160001011000000000⟩ :=
  smaller 0x4365210 0x6453210 4 (by decide +kernel)
theorem n02665 : Solved ⟨7,0x242114110a0907,4,0x1000101160001010000000000⟩ :=
  smaller 0x6521430 0x6534120 6 (by decide +kernel)
theorem n02668 : Solved ⟨9,0x4130282114110a0907,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02671 : Solved ⟨11,0x48444230282114110a0907,0,0x1000100000000000000000000⟩ :=
  smaller 0x76543a98120 0x5463201 5 (by decide +kernel)
theorem n02672 : Solved ⟨11,0x50444230282114110a0907,0,0x1000000000000000000000000⟩ :=
  smaller 0xa8967521430 0x6534120 10 (by decide +kernel)
theorem n02673 : Solved ⟨11,0x60444230282114110a0907,0,0x0⟩ :=
  identify 280 0xdefcb21643798a50 0x3462105 (by decide +kernel)
theorem n02670 : Solved ⟨10,0x444230282114110a0907,1,0x1000101000000000000000000⟩ :=
  fork (s:=⟨10,0x444230282114110a0907,1,0x1000101000000000000000000⟩) (includeChild 72 n02671 (includeChild 80 n02672 (includeChild 96 n02673 (noneLeft _)))) (by decide +kernel)
theorem n02675 : Solved ⟨11,0x50484230282114110a0907,0,0x1000000000000000000000000⟩ :=
  identify 714 0xdcefb467589a2130 0x2561340 (by decide +kernel)
theorem n02676 : Solved ⟨11,0x60484230282114110a0907,0,0x0⟩ :=
  identify 870 0xdcfeb489a7326150 0x2641350 (by decide +kernel)
theorem n02674 : Solved ⟨10,0x484230282114110a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x484230282114110a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n02675 (includeChild 96 n02676 (noneLeft _))) (by decide +kernel)
theorem n02678 : Solved ⟨11,0x60504230282114110a0907,0,0x0⟩ :=
  identify 715 0xdcefb42618a97530 0x2361540 (by decide +kernel)
theorem n02677 : Solved ⟨10,0x504230282114110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504230282114110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02678 (noneLeft _)) (by decide +kernel)
theorem n02679 : Solved ⟨10,0x604230282114110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604230282114110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02669 : Solved ⟨9,0x4230282114110a0907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x4230282114110a0907,2,0x1000101100000000000000000⟩) (includeChild 68 n02670 (includeChild 72 n02674 (includeChild 80 n02677 (includeChild 96 n02679 (noneLeft _))))) (by decide +kernel)
theorem n02680 : Solved ⟨9,0x4430282114110a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x867521430 0x6534120 8 (by decide +kernel)
theorem n02683 : Solved ⟨11,0x60504830282114110a0907,0,0x0⟩ :=
  identify 985 0xedcbf42a89675130 0x2165340 (by decide +kernel)
theorem n02682 : Solved ⟨10,0x504830282114110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504830282114110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02683 (noneLeft _)) (by decide +kernel)
theorem n02684 : Solved ⟨10,0x604830282114110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604830282114110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02681 : Solved ⟨9,0x4830282114110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4830282114110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02682 (includeChild 96 n02684 (noneLeft _))) (by decide +kernel)
theorem n02685 : Solved ⟨9,0x5030282114110a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x867521430 0x6534120 8 (by decide +kernel)
theorem n02686 : Solved ⟨9,0x6030282114110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6030282114110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02667 : Solved ⟨8,0x30282114110a0907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x30282114110a0907,3,0x1000101160000000000000000⟩) (includeChild 65 n02668 (includeChild 66 n02669 (includeChild 68 n02680 (includeChild 72 n02681 (includeChild 80 n02685 (includeChild 96 n02686 (noneLeft _))))))) (by decide +kernel)
theorem n02687 : Solved ⟨8,0x41282114110a0907,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02690 : Solved ⟨10,0x484442282114110a0907,1,0x1000100000000000000000000⟩ :=
  smaller 0x6543987120 0x5463201 5 (by decide +kernel)
theorem n02691 : Solved ⟨10,0x504442282114110a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x6521978340 0x5364102 5 (by decide +kernel)
theorem n02692 : Solved ⟨10,0x604442282114110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604442282114110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02689 : Solved ⟨9,0x4442282114110a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4442282114110a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n02690 (includeChild 80 n02691 (includeChild 96 n02692 (noneLeft _)))) (by decide +kernel)
theorem n02695 : Solved ⟨11,0x60504842282114110a0907,0,0x0⟩ :=
  identify 866 0xdcfeb46a59327810 0x2541360 (by decide +kernel)
theorem n02694 : Solved ⟨10,0x504842282114110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504842282114110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02695 (noneLeft _)) (by decide +kernel)
theorem n02696 : Solved ⟨10,0x604842282114110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604842282114110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02693 : Solved ⟨9,0x4842282114110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4842282114110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02694 (includeChild 96 n02696 (noneLeft _))) (by decide +kernel)
theorem n02698 : Solved ⟨10,0x605042282114110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605042282114110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02697 : Solved ⟨9,0x5042282114110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5042282114110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02698 (noneLeft _)) (by decide +kernel)
theorem n02699 : Solved ⟨9,0x6042282114110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6042282114110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02688 : Solved ⟨8,0x42282114110a0907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42282114110a0907,3,0x1000101100000000000000000⟩) (includeChild 68 n02689 (includeChild 72 n02693 (includeChild 80 n02697 (includeChild 96 n02699 (noneLeft _))))) (by decide +kernel)
theorem n02703 : Solved ⟨11,0x60504844282114110a0907,0,0x0⟩ :=
  identify 713 0xcbfed2a654937810 0x1542630 (by decide +kernel)
theorem n02702 : Solved ⟨10,0x504844282114110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504844282114110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02703 (noneLeft _)) (by decide +kernel)
theorem n02704 : Solved ⟨10,0x604844282114110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604844282114110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02701 : Solved ⟨9,0x4844282114110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844282114110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02702 (includeChild 96 n02704 (noneLeft _))) (by decide +kernel)
theorem n02706 : Solved ⟨10,0x605044282114110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605044282114110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02705 : Solved ⟨9,0x5044282114110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044282114110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02706 (noneLeft _)) (by decide +kernel)
theorem n02707 : Solved ⟨9,0x6044282114110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6044282114110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02700 : Solved ⟨8,0x44282114110a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44282114110a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n02701 (includeChild 80 n02705 (includeChild 96 n02707 (noneLeft _)))) (by decide +kernel)
theorem n02710 : Solved ⟨10,0x605048282114110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048282114110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02709 : Solved ⟨9,0x5048282114110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048282114110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02710 (noneLeft _)) (by decide +kernel)
theorem n02711 : Solved ⟨9,0x6048282114110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048282114110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02708 : Solved ⟨8,0x48282114110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48282114110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02709 (includeChild 96 n02711 (noneLeft _))) (by decide +kernel)
theorem n02713 : Solved ⟨9,0x6050282114110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050282114110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02712 : Solved ⟨8,0x50282114110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50282114110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02713 (noneLeft _)) (by decide +kernel)
theorem n02714 : Solved ⟨8,0x60282114110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60282114110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02666 : Solved ⟨7,0x282114110a0907,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x282114110a0907,4,0x1000101160001000000000000⟩) (includeChild 48 n02667 (includeChild 65 n02687 (includeChild 66 n02688 (includeChild 68 n02700 (includeChild 72 n02708 (includeChild 80 n02712 (includeChild 96 n02714 (noneLeft _)))))))) (by decide +kernel)
theorem n02715 : Solved ⟨7,0x302114110a0907,4,0x1000101160000000000000000⟩ :=
  smaller 0x6521430 0x6534120 6 (by decide +kernel)
theorem n02716 : Solved ⟨7,0x412114110a0907,4,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02719 : Solved ⟨9,0x4844422114110a0907,2,0x1000100000000000000000000⟩ :=
  smaller 0x543876120 0x5463201 5 (by decide +kernel)
theorem n02720 : Solved ⟨9,0x5044422114110a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x867521430 0x6534120 8 (by decide +kernel)
theorem n02721 : Solved ⟨9,0x6044422114110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6044422114110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02718 : Solved ⟨8,0x44422114110a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44422114110a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n02719 (includeChild 80 n02720 (includeChild 96 n02721 (noneLeft _)))) (by decide +kernel)
theorem n02724 : Solved ⟨10,0x605048422114110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048422114110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02723 : Solved ⟨9,0x5048422114110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048422114110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02724 (noneLeft _)) (by decide +kernel)
theorem n02725 : Solved ⟨9,0x6048422114110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048422114110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02722 : Solved ⟨8,0x48422114110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48422114110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02723 (includeChild 96 n02725 (noneLeft _))) (by decide +kernel)
theorem n02727 : Solved ⟨9,0x6050422114110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050422114110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02726 : Solved ⟨8,0x50422114110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50422114110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02727 (noneLeft _)) (by decide +kernel)
theorem n02728 : Solved ⟨8,0x60422114110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60422114110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02717 : Solved ⟨7,0x422114110a0907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x422114110a0907,4,0x1000101100000000000000000⟩) (includeChild 68 n02718 (includeChild 72 n02722 (includeChild 80 n02726 (includeChild 96 n02728 (noneLeft _))))) (by decide +kernel)
theorem n02729 : Solved ⟨7,0x442114110a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x6521430 0x6534120 6 (by decide +kernel)
theorem n02732 : Solved ⟨9,0x6050482114110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050482114110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02731 : Solved ⟨8,0x50482114110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50482114110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02732 (noneLeft _)) (by decide +kernel)
theorem n02733 : Solved ⟨8,0x60482114110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60482114110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02730 : Solved ⟨7,0x482114110a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x482114110a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n02731 (includeChild 96 n02733 (noneLeft _))) (by decide +kernel)
theorem n02734 : Solved ⟨7,0x502114110a0907,4,0x1000000000000000000000000⟩ :=
  smaller 0x6521430 0x6534120 6 (by decide +kernel)
theorem n02735 : Solved ⟨7,0x602114110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x602114110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02663 : Solved ⟨6,0x2114110a0907,5,0x1000101160001011400000000⟩ :=
  fork (s:=⟨6,0x2114110a0907,5,0x1000101160001011400000000⟩) (includeChild 34 n02664 (includeChild 36 n02665 (includeChild 40 n02666 (includeChild 48 n02715 (includeChild 65 n02716 (includeChild 66 n02717 (includeChild 68 n02729 (includeChild 72 n02730 (includeChild 80 n02734 (includeChild 96 n02735 (noneLeft _))))))))))) (by decide +kernel)
theorem n02738 : Solved ⟨8,0x28242214110a0907,3,0x1000101160001000000000000⟩ :=
  smaller 0x43765120 0x6453201 5 (by decide +kernel)
theorem n02739 : Solved ⟨8,0x30242214110a0907,3,0x1000101160000000000000000⟩ :=
  smaller 0x75621430 0x6534120 7 (by decide +kernel)
theorem n02740 : Solved ⟨8,0x41242214110a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n02741 : Solved ⟨8,0x42242214110a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x74365120 0x6453201 7 (by decide +kernel)
theorem n02742 : Solved ⟨8,0x44242214110a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x75621430 0x6534120 7 (by decide +kernel)
theorem n02745 : Solved ⟨10,0x605048242214110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048242214110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02744 : Solved ⟨9,0x5048242214110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048242214110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02745 (noneLeft _)) (by decide +kernel)
theorem n02746 : Solved ⟨9,0x6048242214110a0907,2,0x0⟩ :=
  smaller 0x874365120 0x6453201 8 (by decide +kernel)
theorem n02743 : Solved ⟨8,0x48242214110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48242214110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02744 (includeChild 96 n02746 (noneLeft _))) (by decide +kernel)
theorem n02747 : Solved ⟨8,0x50242214110a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x75621430 0x6534120 7 (by decide +kernel)
theorem n02748 : Solved ⟨8,0x60242214110a0907,3,0x0⟩ :=
  smaller 0x74365120 0x6453201 7 (by decide +kernel)
theorem n02737 : Solved ⟨7,0x242214110a0907,4,0x1000101160001010000000000⟩ :=
  fork (s:=⟨7,0x242214110a0907,4,0x1000101160001010000000000⟩) (includeChild 40 n02738 (includeChild 48 n02739 (includeChild 65 n02740 (includeChild 66 n02741 (includeChild 68 n02742 (includeChild 72 n02743 (includeChild 80 n02747 (includeChild 96 n02748 (noneLeft _))))))))) (by decide +kernel)
theorem n02751 : Solved ⟨9,0x4130282214110a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x765843210 0x5643210 5 (by decide +kernel)
theorem n02753 : Solved ⟨10,0x444230282214110a0907,1,0x1000101000000000000000000⟩ :=
  smaller 0x7659843210 0x5643210 6 (by decide +kernel)
theorem n02755 : Solved ⟨11,0x50484230282214110a0907,0,0x1000000000000000000000000⟩ :=
  identify 710 0xdcefb46759a81320 0x2560341 (by decide +kernel)
theorem n02756 : Solved ⟨11,0x60484230282214110a0907,0,0x0⟩ :=
  identify 868 0xdcfeb49a83716250 0x2640351 (by decide +kernel)
theorem n02754 : Solved ⟨10,0x484230282214110a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x484230282214110a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n02755 (includeChild 96 n02756 (noneLeft _))) (by decide +kernel)
theorem n02758 : Solved ⟨11,0x60504230282214110a0907,0,0x0⟩ :=
  identify 712 0xdcfeb4a981623750 0x2630541 (by decide +kernel)
theorem n02757 : Solved ⟨10,0x504230282214110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504230282214110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02758 (noneLeft _)) (by decide +kernel)
theorem n02759 : Solved ⟨10,0x604230282214110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604230282214110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02752 : Solved ⟨9,0x4230282214110a0907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x4230282214110a0907,2,0x1000101100000000000000000⟩) (includeChild 68 n02753 (includeChild 72 n02754 (includeChild 80 n02757 (includeChild 96 n02759 (noneLeft _))))) (by decide +kernel)
theorem n02762 : Solved ⟨11,0x50484430282214110a0907,0,0x1000000000000000000000000⟩ :=
  identify 287 0xefbdc56789a13420 0x5602134 (by decide +kernel)
theorem n02763 : Solved ⟨11,0x60484430282214110a0907,0,0x0⟩ :=
  identify 291 0xfecbd89a34725160 0x6410235 (by decide +kernel)
theorem n02761 : Solved ⟨10,0x484430282214110a0907,1,0x1000100000000000000000000⟩ :=
  fork (s:=⟨10,0x484430282214110a0907,1,0x1000100000000000000000000⟩) (includeChild 80 n02762 (includeChild 96 n02763 (noneLeft _))) (by decide +kernel)
theorem n02765 : Solved ⟨11,0x60504430282214110a0907,0,0x0⟩ :=
  identify 308 0xfecbd89a21653470 0x6310245 (by decide +kernel)
theorem n02764 : Solved ⟨10,0x504430282214110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504430282214110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02765 (noneLeft _)) (by decide +kernel)
theorem n02766 : Solved ⟨10,0x604430282214110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604430282214110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02760 : Solved ⟨9,0x4430282214110a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4430282214110a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n02761 (includeChild 80 n02764 (includeChild 96 n02766 (noneLeft _)))) (by decide +kernel)
theorem n02769 : Solved ⟨11,0x60504830282214110a0907,0,0x0⟩ :=
  identify 930 0xedfbc4a891352670 0x2601534 (by decide +kernel)
theorem n02768 : Solved ⟨10,0x504830282214110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504830282214110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02769 (noneLeft _)) (by decide +kernel)
theorem n02770 : Solved ⟨10,0x604830282214110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604830282214110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02767 : Solved ⟨9,0x4830282214110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4830282214110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02768 (includeChild 96 n02770 (noneLeft _))) (by decide +kernel)
theorem n02772 : Solved ⟨10,0x605030282214110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605030282214110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02771 : Solved ⟨9,0x5030282214110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5030282214110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02772 (noneLeft _)) (by decide +kernel)
theorem n02773 : Solved ⟨9,0x6030282214110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6030282214110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02750 : Solved ⟨8,0x30282214110a0907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x30282214110a0907,3,0x1000101160000000000000000⟩) (includeChild 65 n02751 (includeChild 66 n02752 (includeChild 68 n02760 (includeChild 72 n02767 (includeChild 80 n02771 (includeChild 96 n02773 (noneLeft _))))))) (by decide +kernel)
theorem n02774 : Solved ⟨8,0x41282214110a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n02776 : Solved ⟨9,0x4442282214110a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n02778 : Solved ⟨10,0x504842282214110a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x6598743210 0x5643210 7 (by decide +kernel)
theorem n02779 : Solved ⟨10,0x604842282214110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604842282214110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02777 : Solved ⟨9,0x4842282214110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4842282214110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02778 (includeChild 96 n02779 (noneLeft _))) (by decide +kernel)
theorem n02781 : Solved ⟨10,0x605042282214110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605042282214110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02780 : Solved ⟨9,0x5042282214110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5042282214110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02781 (noneLeft _)) (by decide +kernel)
theorem n02782 : Solved ⟨9,0x6042282214110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6042282214110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02775 : Solved ⟨8,0x42282214110a0907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42282214110a0907,3,0x1000101100000000000000000⟩) (includeChild 68 n02776 (includeChild 72 n02777 (includeChild 80 n02780 (includeChild 96 n02782 (noneLeft _))))) (by decide +kernel)
theorem n02785 : Solved ⟨10,0x504844282214110a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x6589721430 0x5634120 7 (by decide +kernel)
theorem n02786 : Solved ⟨10,0x604844282214110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604844282214110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02784 : Solved ⟨9,0x4844282214110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844282214110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02785 (includeChild 96 n02786 (noneLeft _))) (by decide +kernel)
theorem n02788 : Solved ⟨10,0x605044282214110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605044282214110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02787 : Solved ⟨9,0x5044282214110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044282214110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02788 (noneLeft _)) (by decide +kernel)
theorem n02789 : Solved ⟨9,0x6044282214110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6044282214110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02783 : Solved ⟨8,0x44282214110a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44282214110a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n02784 (includeChild 80 n02787 (includeChild 96 n02789 (noneLeft _)))) (by decide +kernel)
theorem n02792 : Solved ⟨10,0x605048282214110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048282214110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02791 : Solved ⟨9,0x5048282214110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048282214110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02792 (noneLeft _)) (by decide +kernel)
theorem n02793 : Solved ⟨9,0x6048282214110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048282214110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02790 : Solved ⟨8,0x48282214110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48282214110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02791 (includeChild 96 n02793 (noneLeft _))) (by decide +kernel)
theorem n02795 : Solved ⟨9,0x6050282214110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050282214110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02794 : Solved ⟨8,0x50282214110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50282214110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02795 (noneLeft _)) (by decide +kernel)
theorem n02796 : Solved ⟨8,0x60282214110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60282214110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02749 : Solved ⟨7,0x282214110a0907,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x282214110a0907,4,0x1000101160001000000000000⟩) (includeChild 48 n02750 (includeChild 65 n02774 (includeChild 66 n02775 (includeChild 68 n02783 (includeChild 72 n02790 (includeChild 80 n02794 (includeChild 96 n02796 (noneLeft _)))))))) (by decide +kernel)
theorem n02798 : Solved ⟨8,0x41302214110a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n02800 : Solved ⟨9,0x4442302214110a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n02801 : Solved ⟨9,0x4842302214110a0907,2,0x1000100000000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n02803 : Solved ⟨10,0x605042302214110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605042302214110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02802 : Solved ⟨9,0x5042302214110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5042302214110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02803 (noneLeft _)) (by decide +kernel)
theorem n02804 : Solved ⟨9,0x6042302214110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6042302214110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02799 : Solved ⟨8,0x42302214110a0907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42302214110a0907,3,0x1000101100000000000000000⟩) (includeChild 68 n02800 (includeChild 72 n02801 (includeChild 80 n02802 (includeChild 96 n02804 (noneLeft _))))) (by decide +kernel)
theorem n02807 : Solved ⟨10,0x504844302214110a0907,1,0x1000000000000000000000000⟩ :=
  smaller 0x6589721430 0x5634120 6 (by decide +kernel)
theorem n02808 : Solved ⟨10,0x604844302214110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604844302214110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02806 : Solved ⟨9,0x4844302214110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844302214110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02807 (includeChild 96 n02808 (noneLeft _))) (by decide +kernel)
theorem n02809 : Solved ⟨9,0x5044302214110a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x658721430 0x5634120 6 (by decide +kernel)
theorem n02810 : Solved ⟨9,0x6044302214110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6044302214110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02805 : Solved ⟨8,0x44302214110a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44302214110a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n02806 (includeChild 80 n02809 (includeChild 96 n02810 (noneLeft _)))) (by decide +kernel)
theorem n02813 : Solved ⟨10,0x605048302214110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048302214110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02812 : Solved ⟨9,0x5048302214110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048302214110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02813 (noneLeft _)) (by decide +kernel)
theorem n02814 : Solved ⟨9,0x6048302214110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048302214110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02811 : Solved ⟨8,0x48302214110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48302214110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02812 (includeChild 96 n02814 (noneLeft _))) (by decide +kernel)
theorem n02816 : Solved ⟨9,0x6050302214110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050302214110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02815 : Solved ⟨8,0x50302214110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50302214110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02816 (noneLeft _)) (by decide +kernel)
theorem n02817 : Solved ⟨8,0x60302214110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60302214110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02797 : Solved ⟨7,0x302214110a0907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x302214110a0907,4,0x1000101160000000000000000⟩) (includeChild 65 n02798 (includeChild 66 n02799 (includeChild 68 n02805 (includeChild 72 n02811 (includeChild 80 n02815 (includeChild 96 n02817 (noneLeft _))))))) (by decide +kernel)
theorem n02818 : Solved ⟨7,0x412214110a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n02820 : Solved ⟨8,0x44422214110a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n02821 : Solved ⟨8,0x48422214110a0907,3,0x1000100000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n02822 : Solved ⟨8,0x50422214110a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n02823 : Solved ⟨8,0x60422214110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60422214110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02819 : Solved ⟨7,0x422214110a0907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x422214110a0907,4,0x1000101100000000000000000⟩) (includeChild 68 n02820 (includeChild 72 n02821 (includeChild 80 n02822 (includeChild 96 n02823 (noneLeft _))))) (by decide +kernel)
theorem n02825 : Solved ⟨8,0x48442214110a0907,3,0x1000100000000000000000000⟩ :=
  smaller 0x57621430 0x5634120 6 (by decide +kernel)
theorem n02826 : Solved ⟨8,0x50442214110a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x57621430 0x5634120 6 (by decide +kernel)
theorem n02827 : Solved ⟨8,0x60442214110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60442214110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02824 : Solved ⟨7,0x442214110a0907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x442214110a0907,4,0x1000101000000000000000000⟩) (includeChild 72 n02825 (includeChild 80 n02826 (includeChild 96 n02827 (noneLeft _)))) (by decide +kernel)
theorem n02830 : Solved ⟨9,0x6050482214110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050482214110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02829 : Solved ⟨8,0x50482214110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50482214110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02830 (noneLeft _)) (by decide +kernel)
theorem n02831 : Solved ⟨8,0x60482214110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60482214110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02828 : Solved ⟨7,0x482214110a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x482214110a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n02829 (includeChild 96 n02831 (noneLeft _))) (by decide +kernel)
theorem n02833 : Solved ⟨8,0x60502214110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60502214110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02832 : Solved ⟨7,0x502214110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x502214110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n02833 (noneLeft _)) (by decide +kernel)
theorem n02834 : Solved ⟨7,0x602214110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x602214110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02736 : Solved ⟨6,0x2214110a0907,5,0x1000101160001011000000000⟩ :=
  fork (s:=⟨6,0x2214110a0907,5,0x1000101160001011000000000⟩) (includeChild 36 n02737 (includeChild 40 n02749 (includeChild 48 n02797 (includeChild 65 n02818 (includeChild 66 n02819 (includeChild 68 n02824 (includeChild 72 n02828 (includeChild 80 n02832 (includeChild 96 n02834 (noneLeft _)))))))))) (by decide +kernel)
theorem n02835 : Solved ⟨6,0x2414110a0907,5,0x1000101160001010000000000⟩ :=
  smaller 0x521430 0x6534120 5 (by decide +kernel)
theorem n02838 : Solved ⟨8,0x41302814110a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n02839 : Solved ⟨8,0x42302814110a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n02840 : Solved ⟨8,0x44302814110a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n02843 : Solved ⟨10,0x605048302814110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048302814110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02842 : Solved ⟨9,0x5048302814110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048302814110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02843 (noneLeft _)) (by decide +kernel)
theorem n02844 : Solved ⟨9,0x6048302814110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048302814110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02841 : Solved ⟨8,0x48302814110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48302814110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02842 (includeChild 96 n02844 (noneLeft _))) (by decide +kernel)
theorem n02845 : Solved ⟨8,0x50302814110a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x75621430 0x6534120 7 (by decide +kernel)
theorem n02846 : Solved ⟨8,0x60302814110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60302814110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02837 : Solved ⟨7,0x302814110a0907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x302814110a0907,4,0x1000101160000000000000000⟩) (includeChild 65 n02838 (includeChild 66 n02839 (includeChild 68 n02840 (includeChild 72 n02841 (includeChild 80 n02845 (includeChild 96 n02846 (noneLeft _))))))) (by decide +kernel)
theorem n02847 : Solved ⟨7,0x412814110a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n02848 : Solved ⟨7,0x422814110a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n02849 : Solved ⟨7,0x442814110a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n02851 : Solved ⟨8,0x50482814110a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n02852 : Solved ⟨8,0x60482814110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60482814110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02850 : Solved ⟨7,0x482814110a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x482814110a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n02851 (includeChild 96 n02852 (noneLeft _))) (by decide +kernel)
theorem n02854 : Solved ⟨8,0x60502814110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60502814110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02853 : Solved ⟨7,0x502814110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x502814110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n02854 (noneLeft _)) (by decide +kernel)
theorem n02855 : Solved ⟨7,0x602814110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x602814110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02836 : Solved ⟨6,0x2814110a0907,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x2814110a0907,5,0x1000101160001000000000000⟩) (includeChild 48 n02837 (includeChild 65 n02847 (includeChild 66 n02848 (includeChild 68 n02849 (includeChild 72 n02850 (includeChild 80 n02853 (includeChild 96 n02855 (noneLeft _)))))))) (by decide +kernel)
theorem n02856 : Solved ⟨6,0x3014110a0907,5,0x1000101160000000000000000⟩ :=
  smaller 0x521430 0x6534120 5 (by decide +kernel)
theorem n02857 : Solved ⟨6,0x4114110a0907,5,0x1000101140000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02858 : Solved ⟨6,0x4214110a0907,5,0x1000101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02859 : Solved ⟨6,0x4414110a0907,5,0x1000101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02860 : Solved ⟨6,0x4814110a0907,5,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02861 : Solved ⟨6,0x5014110a0907,5,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n02862 : Solved ⟨6,0x6014110a0907,5,0x0⟩ :=
  fork (s:=⟨6,0x6014110a0907,5,0x0⟩) (noneLeft _) (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n02865 : Solved ⟨7,0x222118110a0907,4,0x1000101160001011000000000⟩ :=
  smaller 0x4365210 0x6453210 4 (by decide +kernel)
theorem n02866 : Solved ⟨7,0x242118110a0907,4,0x1000101160001010000000000⟩ :=
  smaller 0x4365210 0x6453210 4 (by decide +kernel)
theorem n02869 : Solved ⟨9,0x4130282118110a0907,2,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02871 : Solved ⟨10,0x444230282118110a0907,1,0x1000101000000000000000000⟩ :=
  smaller 0x7654398120 0x5463201 4 (by decide +kernel)
theorem n02872 : Solved ⟨10,0x484230282118110a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02874 : Solved ⟨11,0x60504230282118110a0907,0,0x0⟩ :=
  identify 894 0xedcfb8a926417530 0x2613540 (by decide +kernel)
theorem n02873 : Solved ⟨10,0x504230282118110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504230282118110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02874 (noneLeft _)) (by decide +kernel)
theorem n02875 : Solved ⟨10,0x604230282118110a0907,1,0x0⟩ :=
  smaller 0x9874365210 0x6453210 9 (by decide +kernel)
theorem n02870 : Solved ⟨9,0x4230282118110a0907,2,0x1000101100000000000000000⟩ :=
  fork (s:=⟨9,0x4230282118110a0907,2,0x1000101100000000000000000⟩) (includeChild 68 n02871 (includeChild 72 n02872 (includeChild 80 n02873 (includeChild 96 n02875 (noneLeft _))))) (by decide +kernel)
theorem n02877 : Solved ⟨10,0x484430282118110a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02879 : Solved ⟨11,0x60504430282118110a0907,0,0x0⟩ :=
  identify 1011 0xcbedf28a97654310 0x1265430 (by decide +kernel)
theorem n02878 : Solved ⟨10,0x504430282118110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504430282118110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02879 (noneLeft _)) (by decide +kernel)
theorem n02880 : Solved ⟨10,0x604430282118110a0907,1,0x0⟩ :=
  smaller 0x9874365210 0x6453210 9 (by decide +kernel)
theorem n02876 : Solved ⟨9,0x4430282118110a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4430282118110a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n02877 (includeChild 80 n02878 (includeChild 96 n02880 (noneLeft _)))) (by decide +kernel)
theorem n02881 : Solved ⟨9,0x4830282118110a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02883 : Solved ⟨10,0x605030282118110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605030282118110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02882 : Solved ⟨9,0x5030282118110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5030282118110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02883 (noneLeft _)) (by decide +kernel)
theorem n02884 : Solved ⟨9,0x6030282118110a0907,2,0x0⟩ :=
  smaller 0x874365210 0x6453210 8 (by decide +kernel)
theorem n02868 : Solved ⟨8,0x30282118110a0907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x30282118110a0907,3,0x1000101160000000000000000⟩) (includeChild 65 n02869 (includeChild 66 n02870 (includeChild 68 n02876 (includeChild 72 n02881 (includeChild 80 n02882 (includeChild 96 n02884 (noneLeft _))))))) (by decide +kernel)
theorem n02885 : Solved ⟨8,0x41282118110a0907,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02887 : Solved ⟨9,0x4442282118110a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x654387120 0x5463201 4 (by decide +kernel)
theorem n02888 : Solved ⟨9,0x4842282118110a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02890 : Solved ⟨10,0x605042282118110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605042282118110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02889 : Solved ⟨9,0x5042282118110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5042282118110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02890 (noneLeft _)) (by decide +kernel)
theorem n02891 : Solved ⟨9,0x6042282118110a0907,2,0x0⟩ :=
  smaller 0x874365210 0x6453210 8 (by decide +kernel)
theorem n02886 : Solved ⟨8,0x42282118110a0907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42282118110a0907,3,0x1000101100000000000000000⟩) (includeChild 68 n02887 (includeChild 72 n02888 (includeChild 80 n02889 (includeChild 96 n02891 (noneLeft _))))) (by decide +kernel)
theorem n02893 : Solved ⟨9,0x4844282118110a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02895 : Solved ⟨10,0x605044282118110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605044282118110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02894 : Solved ⟨9,0x5044282118110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044282118110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02895 (noneLeft _)) (by decide +kernel)
theorem n02896 : Solved ⟨9,0x6044282118110a0907,2,0x0⟩ :=
  smaller 0x874365210 0x6453210 8 (by decide +kernel)
theorem n02892 : Solved ⟨8,0x44282118110a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44282118110a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n02893 (includeChild 80 n02894 (includeChild 96 n02896 (noneLeft _)))) (by decide +kernel)
theorem n02897 : Solved ⟨8,0x48282118110a0907,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02899 : Solved ⟨9,0x6050282118110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050282118110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02898 : Solved ⟨8,0x50282118110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50282118110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02899 (noneLeft _)) (by decide +kernel)
theorem n02900 : Solved ⟨8,0x60282118110a0907,3,0x0⟩ :=
  smaller 0x74365210 0x6453210 7 (by decide +kernel)
theorem n02867 : Solved ⟨7,0x282118110a0907,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x282118110a0907,4,0x1000101160001000000000000⟩) (includeChild 48 n02868 (includeChild 65 n02885 (includeChild 66 n02886 (includeChild 68 n02892 (includeChild 72 n02897 (includeChild 80 n02898 (includeChild 96 n02900 (noneLeft _)))))))) (by decide +kernel)
theorem n02902 : Solved ⟨8,0x41302118110a0907,3,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02904 : Solved ⟨9,0x4442302118110a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x654387120 0x5463201 4 (by decide +kernel)
theorem n02907 : Solved ⟨11,0x60504842302118110a0907,0,0x0⟩ :=
  identify 890 0xedcfb6a527481930 0x2513460 (by decide +kernel)
theorem n02906 : Solved ⟨10,0x504842302118110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504842302118110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02907 (noneLeft _)) (by decide +kernel)
theorem n02908 : Solved ⟨10,0x604842302118110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604842302118110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02905 : Solved ⟨9,0x4842302118110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4842302118110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02906 (includeChild 96 n02908 (noneLeft _))) (by decide +kernel)
theorem n02910 : Solved ⟨10,0x605042302118110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605042302118110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02909 : Solved ⟨9,0x5042302118110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5042302118110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02910 (noneLeft _)) (by decide +kernel)
theorem n02911 : Solved ⟨9,0x6042302118110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6042302118110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02903 : Solved ⟨8,0x42302118110a0907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42302118110a0907,3,0x1000101100000000000000000⟩) (includeChild 68 n02904 (includeChild 72 n02905 (includeChild 80 n02909 (includeChild 96 n02911 (noneLeft _))))) (by decide +kernel)
theorem n02915 : Solved ⟨11,0x60504844302118110a0907,0,0x0⟩ :=
  identify 983 0xedcbf726a5493810 0x2154360 (by decide +kernel)
theorem n02914 : Solved ⟨10,0x504844302118110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504844302118110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02915 (noneLeft _)) (by decide +kernel)
theorem n02916 : Solved ⟨10,0x604844302118110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604844302118110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02913 : Solved ⟨9,0x4844302118110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844302118110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02914 (includeChild 96 n02916 (noneLeft _))) (by decide +kernel)
theorem n02918 : Solved ⟨10,0x605044302118110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605044302118110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02917 : Solved ⟨9,0x5044302118110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044302118110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02918 (noneLeft _)) (by decide +kernel)
theorem n02919 : Solved ⟨9,0x6044302118110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6044302118110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02912 : Solved ⟨8,0x44302118110a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44302118110a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n02913 (includeChild 80 n02917 (includeChild 96 n02919 (noneLeft _)))) (by decide +kernel)
theorem n02922 : Solved ⟨10,0x605048302118110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048302118110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02921 : Solved ⟨9,0x5048302118110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048302118110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02922 (noneLeft _)) (by decide +kernel)
theorem n02923 : Solved ⟨9,0x6048302118110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048302118110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02920 : Solved ⟨8,0x48302118110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48302118110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02921 (includeChild 96 n02923 (noneLeft _))) (by decide +kernel)
theorem n02925 : Solved ⟨9,0x6050302118110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050302118110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02924 : Solved ⟨8,0x50302118110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50302118110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02925 (noneLeft _)) (by decide +kernel)
theorem n02926 : Solved ⟨8,0x60302118110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60302118110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02901 : Solved ⟨7,0x302118110a0907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x302118110a0907,4,0x1000101160000000000000000⟩) (includeChild 65 n02902 (includeChild 66 n02903 (includeChild 68 n02912 (includeChild 72 n02920 (includeChild 80 n02924 (includeChild 96 n02926 (noneLeft _))))))) (by decide +kernel)
theorem n02927 : Solved ⟨7,0x412118110a0907,4,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n02929 : Solved ⟨8,0x44422118110a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x54376120 0x5463201 4 (by decide +kernel)
theorem n02932 : Solved ⟨10,0x605048422118110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048422118110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02931 : Solved ⟨9,0x5048422118110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048422118110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02932 (noneLeft _)) (by decide +kernel)
theorem n02933 : Solved ⟨9,0x6048422118110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048422118110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02930 : Solved ⟨8,0x48422118110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48422118110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02931 (includeChild 96 n02933 (noneLeft _))) (by decide +kernel)
theorem n02935 : Solved ⟨9,0x6050422118110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050422118110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02934 : Solved ⟨8,0x50422118110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50422118110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02935 (noneLeft _)) (by decide +kernel)
theorem n02936 : Solved ⟨8,0x60422118110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60422118110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02928 : Solved ⟨7,0x422118110a0907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x422118110a0907,4,0x1000101100000000000000000⟩) (includeChild 68 n02929 (includeChild 72 n02930 (includeChild 80 n02934 (includeChild 96 n02936 (noneLeft _))))) (by decide +kernel)
theorem n02940 : Solved ⟨10,0x605048442118110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048442118110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02939 : Solved ⟨9,0x5048442118110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048442118110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02940 (noneLeft _)) (by decide +kernel)
theorem n02941 : Solved ⟨9,0x6048442118110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048442118110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02938 : Solved ⟨8,0x48442118110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48442118110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02939 (includeChild 96 n02941 (noneLeft _))) (by decide +kernel)
theorem n02943 : Solved ⟨9,0x6050442118110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050442118110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02942 : Solved ⟨8,0x50442118110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50442118110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02943 (noneLeft _)) (by decide +kernel)
theorem n02944 : Solved ⟨8,0x60442118110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60442118110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02937 : Solved ⟨7,0x442118110a0907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x442118110a0907,4,0x1000101000000000000000000⟩) (includeChild 72 n02938 (includeChild 80 n02942 (includeChild 96 n02944 (noneLeft _)))) (by decide +kernel)
theorem n02947 : Solved ⟨9,0x6050482118110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050482118110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02946 : Solved ⟨8,0x50482118110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50482118110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02947 (noneLeft _)) (by decide +kernel)
theorem n02948 : Solved ⟨8,0x60482118110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60482118110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02945 : Solved ⟨7,0x482118110a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x482118110a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n02946 (includeChild 96 n02948 (noneLeft _))) (by decide +kernel)
theorem n02950 : Solved ⟨8,0x60502118110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60502118110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02949 : Solved ⟨7,0x502118110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x502118110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n02950 (noneLeft _)) (by decide +kernel)
theorem n02951 : Solved ⟨7,0x602118110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x602118110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02864 : Solved ⟨6,0x2118110a0907,5,0x1000101160001011400000000⟩ :=
  fork (s:=⟨6,0x2118110a0907,5,0x1000101160001011400000000⟩) (includeChild 34 n02865 (includeChild 36 n02866 (includeChild 40 n02867 (includeChild 48 n02901 (includeChild 65 n02927 (includeChild 66 n02928 (includeChild 68 n02937 (includeChild 72 n02945 (includeChild 80 n02949 (includeChild 96 n02951 (noneLeft _))))))))))) (by decide +kernel)
theorem n02953 : Solved ⟨7,0x242218110a0907,4,0x1000101160001010000000000⟩ :=
  smaller 0x4365120 0x6453201 4 (by decide +kernel)
theorem n02956 : Solved ⟨9,0x4130282218110a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x765843210 0x5643210 5 (by decide +kernel)
theorem n02957 : Solved ⟨9,0x4230282218110a0907,2,0x1000101100000000000000000⟩ :=
  smaller 0x874365120 0x6453201 8 (by decide +kernel)
theorem n02959 : Solved ⟨10,0x484430282218110a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02961 : Solved ⟨11,0x60504430282218110a0907,0,0x0⟩ :=
  identify 969 0xedfcb89a25134670 0x2610345 (by decide +kernel)
theorem n02960 : Solved ⟨10,0x504430282218110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504430282218110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02961 (noneLeft _)) (by decide +kernel)
theorem n02962 : Solved ⟨10,0x604430282218110a0907,1,0x0⟩ :=
  smaller 0x9874365120 0x6453201 9 (by decide +kernel)
theorem n02958 : Solved ⟨9,0x4430282218110a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4430282218110a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n02959 (includeChild 80 n02960 (includeChild 96 n02962 (noneLeft _)))) (by decide +kernel)
theorem n02963 : Solved ⟨9,0x4830282218110a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02965 : Solved ⟨10,0x605030282218110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605030282218110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02964 : Solved ⟨9,0x5030282218110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5030282218110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02965 (noneLeft _)) (by decide +kernel)
theorem n02966 : Solved ⟨9,0x6030282218110a0907,2,0x0⟩ :=
  smaller 0x874365120 0x6453201 8 (by decide +kernel)
theorem n02955 : Solved ⟨8,0x30282218110a0907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x30282218110a0907,3,0x1000101160000000000000000⟩) (includeChild 65 n02956 (includeChild 66 n02957 (includeChild 68 n02958 (includeChild 72 n02963 (includeChild 80 n02964 (includeChild 96 n02966 (noneLeft _))))))) (by decide +kernel)
theorem n02967 : Solved ⟨8,0x41282218110a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n02968 : Solved ⟨8,0x42282218110a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x74365120 0x6453201 7 (by decide +kernel)
theorem n02970 : Solved ⟨9,0x4844282218110a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02972 : Solved ⟨10,0x605044282218110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605044282218110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02971 : Solved ⟨9,0x5044282218110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044282218110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02972 (noneLeft _)) (by decide +kernel)
theorem n02973 : Solved ⟨9,0x6044282218110a0907,2,0x0⟩ :=
  smaller 0x874365120 0x6453201 8 (by decide +kernel)
theorem n02969 : Solved ⟨8,0x44282218110a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44282218110a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n02970 (includeChild 80 n02971 (includeChild 96 n02973 (noneLeft _)))) (by decide +kernel)
theorem n02974 : Solved ⟨8,0x48282218110a0907,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n02976 : Solved ⟨9,0x6050282218110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050282218110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02975 : Solved ⟨8,0x50282218110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50282218110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02976 (noneLeft _)) (by decide +kernel)
theorem n02977 : Solved ⟨8,0x60282218110a0907,3,0x0⟩ :=
  smaller 0x74365120 0x6453201 7 (by decide +kernel)
theorem n02954 : Solved ⟨7,0x282218110a0907,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x282218110a0907,4,0x1000101160001000000000000⟩) (includeChild 48 n02955 (includeChild 65 n02967 (includeChild 66 n02968 (includeChild 68 n02969 (includeChild 72 n02974 (includeChild 80 n02975 (includeChild 96 n02977 (noneLeft _)))))))) (by decide +kernel)
theorem n02979 : Solved ⟨8,0x41302218110a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n02981 : Solved ⟨9,0x4442302218110a0907,2,0x1000101000000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n02982 : Solved ⟨9,0x4842302218110a0907,2,0x1000100000000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n02984 : Solved ⟨10,0x605042302218110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605042302218110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02983 : Solved ⟨9,0x5042302218110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5042302218110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02984 (noneLeft _)) (by decide +kernel)
theorem n02985 : Solved ⟨9,0x6042302218110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6042302218110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02980 : Solved ⟨8,0x42302218110a0907,3,0x1000101100000000000000000⟩ :=
  fork (s:=⟨8,0x42302218110a0907,3,0x1000101100000000000000000⟩) (includeChild 68 n02981 (includeChild 72 n02982 (includeChild 80 n02983 (includeChild 96 n02985 (noneLeft _))))) (by decide +kernel)
theorem n02989 : Solved ⟨11,0x60504844302218110a0907,0,0x0⟩ :=
  identify 932 0xedfbc756a1324890 0x2501346 (by decide +kernel)
theorem n02988 : Solved ⟨10,0x504844302218110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504844302218110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n02989 (noneLeft _)) (by decide +kernel)
theorem n02990 : Solved ⟨10,0x604844302218110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604844302218110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02987 : Solved ⟨9,0x4844302218110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844302218110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n02988 (includeChild 96 n02990 (noneLeft _))) (by decide +kernel)
theorem n02992 : Solved ⟨10,0x605044302218110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605044302218110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02991 : Solved ⟨9,0x5044302218110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044302218110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02992 (noneLeft _)) (by decide +kernel)
theorem n02993 : Solved ⟨9,0x6044302218110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6044302218110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02986 : Solved ⟨8,0x44302218110a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44302218110a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n02987 (includeChild 80 n02991 (includeChild 96 n02993 (noneLeft _)))) (by decide +kernel)
theorem n02996 : Solved ⟨10,0x605048302218110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048302218110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02995 : Solved ⟨9,0x5048302218110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048302218110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n02996 (noneLeft _)) (by decide +kernel)
theorem n02997 : Solved ⟨9,0x6048302218110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048302218110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02994 : Solved ⟨8,0x48302218110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48302218110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n02995 (includeChild 96 n02997 (noneLeft _))) (by decide +kernel)
theorem n02999 : Solved ⟨9,0x6050302218110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050302218110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02998 : Solved ⟨8,0x50302218110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50302218110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n02999 (noneLeft _)) (by decide +kernel)
theorem n03000 : Solved ⟨8,0x60302218110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60302218110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02978 : Solved ⟨7,0x302218110a0907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x302218110a0907,4,0x1000101160000000000000000⟩) (includeChild 65 n02979 (includeChild 66 n02980 (includeChild 68 n02986 (includeChild 72 n02994 (includeChild 80 n02998 (includeChild 96 n03000 (noneLeft _))))))) (by decide +kernel)
theorem n03001 : Solved ⟨7,0x412218110a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03003 : Solved ⟨8,0x44422218110a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n03004 : Solved ⟨8,0x48422218110a0907,3,0x1000100000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n03005 : Solved ⟨8,0x50422218110a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n03006 : Solved ⟨8,0x60422218110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60422218110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03002 : Solved ⟨7,0x422218110a0907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x422218110a0907,4,0x1000101100000000000000000⟩) (includeChild 68 n03003 (includeChild 72 n03004 (includeChild 80 n03005 (includeChild 96 n03006 (noneLeft _))))) (by decide +kernel)
theorem n03010 : Solved ⟨10,0x605048442218110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048442218110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03009 : Solved ⟨9,0x5048442218110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048442218110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n03010 (noneLeft _)) (by decide +kernel)
theorem n03011 : Solved ⟨9,0x6048442218110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048442218110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03008 : Solved ⟨8,0x48442218110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48442218110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n03009 (includeChild 96 n03011 (noneLeft _))) (by decide +kernel)
theorem n03013 : Solved ⟨9,0x6050442218110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050442218110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03012 : Solved ⟨8,0x50442218110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50442218110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03013 (noneLeft _)) (by decide +kernel)
theorem n03014 : Solved ⟨8,0x60442218110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60442218110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03007 : Solved ⟨7,0x442218110a0907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x442218110a0907,4,0x1000101000000000000000000⟩) (includeChild 72 n03008 (includeChild 80 n03012 (includeChild 96 n03014 (noneLeft _)))) (by decide +kernel)
theorem n03017 : Solved ⟨9,0x6050482218110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050482218110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03016 : Solved ⟨8,0x50482218110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50482218110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03017 (noneLeft _)) (by decide +kernel)
theorem n03018 : Solved ⟨8,0x60482218110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60482218110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03015 : Solved ⟨7,0x482218110a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x482218110a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n03016 (includeChild 96 n03018 (noneLeft _))) (by decide +kernel)
theorem n03020 : Solved ⟨8,0x60502218110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60502218110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03019 : Solved ⟨7,0x502218110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x502218110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03020 (noneLeft _)) (by decide +kernel)
theorem n03021 : Solved ⟨7,0x602218110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x602218110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02952 : Solved ⟨6,0x2218110a0907,5,0x1000101160001011000000000⟩ :=
  fork (s:=⟨6,0x2218110a0907,5,0x1000101160001011000000000⟩) (includeChild 36 n02953 (includeChild 40 n02954 (includeChild 48 n02978 (includeChild 65 n03001 (includeChild 66 n03002 (includeChild 68 n03007 (includeChild 72 n03015 (includeChild 80 n03019 (includeChild 96 n03021 (noneLeft _)))))))))) (by decide +kernel)
theorem n03025 : Solved ⟨9,0x4130282418110a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x765843210 0x5643210 5 (by decide +kernel)
theorem n03026 : Solved ⟨9,0x4230282418110a0907,2,0x1000101100000000000000000⟩ :=
  smaller 0x765843210 0x5643210 5 (by decide +kernel)
theorem n03028 : Solved ⟨10,0x484430282418110a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n03030 : Solved ⟨11,0x60504430282418110a0907,0,0x0⟩ :=
  identify 933 0xdcfbe28a93157640 0x1602543 (by decide +kernel)
theorem n03029 : Solved ⟨10,0x504430282418110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504430282418110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n03030 (noneLeft _)) (by decide +kernel)
theorem n03031 : Solved ⟨10,0x604430282418110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604430282418110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03027 : Solved ⟨9,0x4430282418110a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4430282418110a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n03028 (includeChild 80 n03029 (includeChild 96 n03031 (noneLeft _)))) (by decide +kernel)
theorem n03032 : Solved ⟨9,0x4830282418110a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n03034 : Solved ⟨10,0x605030282418110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605030282418110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03033 : Solved ⟨9,0x5030282418110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5030282418110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n03034 (noneLeft _)) (by decide +kernel)
theorem n03035 : Solved ⟨9,0x6030282418110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6030282418110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03024 : Solved ⟨8,0x30282418110a0907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x30282418110a0907,3,0x1000101160000000000000000⟩) (includeChild 65 n03025 (includeChild 66 n03026 (includeChild 68 n03027 (includeChild 72 n03032 (includeChild 80 n03033 (includeChild 96 n03035 (noneLeft _))))))) (by decide +kernel)
theorem n03036 : Solved ⟨8,0x41282418110a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n03037 : Solved ⟨8,0x42282418110a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n03039 : Solved ⟨9,0x4844282418110a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n03041 : Solved ⟨10,0x605044282418110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605044282418110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03040 : Solved ⟨9,0x5044282418110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044282418110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n03041 (noneLeft _)) (by decide +kernel)
theorem n03042 : Solved ⟨9,0x6044282418110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6044282418110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03038 : Solved ⟨8,0x44282418110a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44282418110a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n03039 (includeChild 80 n03040 (includeChild 96 n03042 (noneLeft _)))) (by decide +kernel)
theorem n03043 : Solved ⟨8,0x48282418110a0907,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n03045 : Solved ⟨9,0x6050282418110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050282418110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03044 : Solved ⟨8,0x50282418110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50282418110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03045 (noneLeft _)) (by decide +kernel)
theorem n03046 : Solved ⟨8,0x60282418110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60282418110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03023 : Solved ⟨7,0x282418110a0907,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x282418110a0907,4,0x1000101160001000000000000⟩) (includeChild 48 n03024 (includeChild 65 n03036 (includeChild 66 n03037 (includeChild 68 n03038 (includeChild 72 n03043 (includeChild 80 n03044 (includeChild 96 n03046 (noneLeft _)))))))) (by decide +kernel)
theorem n03048 : Solved ⟨8,0x41302418110a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n03049 : Solved ⟨8,0x42302418110a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n03051 : Solved ⟨9,0x4844302418110a0907,2,0x1000100000000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n03053 : Solved ⟨10,0x605044302418110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605044302418110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03052 : Solved ⟨9,0x5044302418110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044302418110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n03053 (noneLeft _)) (by decide +kernel)
theorem n03054 : Solved ⟨9,0x6044302418110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6044302418110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03050 : Solved ⟨8,0x44302418110a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44302418110a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n03051 (includeChild 80 n03052 (includeChild 96 n03054 (noneLeft _)))) (by decide +kernel)
theorem n03057 : Solved ⟨10,0x605048302418110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048302418110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03056 : Solved ⟨9,0x5048302418110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048302418110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n03057 (noneLeft _)) (by decide +kernel)
theorem n03058 : Solved ⟨9,0x6048302418110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048302418110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03055 : Solved ⟨8,0x48302418110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48302418110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n03056 (includeChild 96 n03058 (noneLeft _))) (by decide +kernel)
theorem n03060 : Solved ⟨9,0x6050302418110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050302418110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03059 : Solved ⟨8,0x50302418110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50302418110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03060 (noneLeft _)) (by decide +kernel)
theorem n03061 : Solved ⟨8,0x60302418110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60302418110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03047 : Solved ⟨7,0x302418110a0907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x302418110a0907,4,0x1000101160000000000000000⟩) (includeChild 65 n03048 (includeChild 66 n03049 (includeChild 68 n03050 (includeChild 72 n03055 (includeChild 80 n03059 (includeChild 96 n03061 (noneLeft _))))))) (by decide +kernel)
theorem n03062 : Solved ⟨7,0x412418110a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03063 : Solved ⟨7,0x422418110a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03065 : Solved ⟨8,0x48442418110a0907,3,0x1000100000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n03066 : Solved ⟨8,0x50442418110a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n03067 : Solved ⟨8,0x60442418110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60442418110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03064 : Solved ⟨7,0x442418110a0907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x442418110a0907,4,0x1000101000000000000000000⟩) (includeChild 72 n03065 (includeChild 80 n03066 (includeChild 96 n03067 (noneLeft _)))) (by decide +kernel)
theorem n03070 : Solved ⟨9,0x6050482418110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050482418110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03069 : Solved ⟨8,0x50482418110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50482418110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03070 (noneLeft _)) (by decide +kernel)
theorem n03071 : Solved ⟨8,0x60482418110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60482418110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03068 : Solved ⟨7,0x482418110a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x482418110a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n03069 (includeChild 96 n03071 (noneLeft _))) (by decide +kernel)
theorem n03073 : Solved ⟨8,0x60502418110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60502418110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03072 : Solved ⟨7,0x502418110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x502418110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03073 (noneLeft _)) (by decide +kernel)
theorem n03074 : Solved ⟨7,0x602418110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x602418110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03022 : Solved ⟨6,0x2418110a0907,5,0x1000101160001010000000000⟩ :=
  fork (s:=⟨6,0x2418110a0907,5,0x1000101160001010000000000⟩) (includeChild 40 n03023 (includeChild 48 n03047 (includeChild 65 n03062 (includeChild 66 n03063 (includeChild 68 n03064 (includeChild 72 n03068 (includeChild 80 n03072 (includeChild 96 n03074 (noneLeft _))))))))) (by decide +kernel)
theorem n03077 : Solved ⟨8,0x41302818110a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n03078 : Solved ⟨8,0x42302818110a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n03079 : Solved ⟨8,0x44302818110a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n03080 : Solved ⟨8,0x48302818110a0907,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n03082 : Solved ⟨9,0x6050302818110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050302818110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03081 : Solved ⟨8,0x50302818110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50302818110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03082 (noneLeft _)) (by decide +kernel)
theorem n03083 : Solved ⟨8,0x60302818110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60302818110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03076 : Solved ⟨7,0x302818110a0907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x302818110a0907,4,0x1000101160000000000000000⟩) (includeChild 65 n03077 (includeChild 66 n03078 (includeChild 68 n03079 (includeChild 72 n03080 (includeChild 80 n03081 (includeChild 96 n03083 (noneLeft _))))))) (by decide +kernel)
theorem n03084 : Solved ⟨7,0x412818110a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03085 : Solved ⟨7,0x422818110a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03086 : Solved ⟨7,0x442818110a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03087 : Solved ⟨7,0x482818110a0907,4,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n03089 : Solved ⟨8,0x60502818110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60502818110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03088 : Solved ⟨7,0x502818110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x502818110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03089 (noneLeft _)) (by decide +kernel)
theorem n03090 : Solved ⟨7,0x602818110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x602818110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03075 : Solved ⟨6,0x2818110a0907,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x2818110a0907,5,0x1000101160001000000000000⟩) (includeChild 48 n03076 (includeChild 65 n03084 (includeChild 66 n03085 (includeChild 68 n03086 (includeChild 72 n03087 (includeChild 80 n03088 (includeChild 96 n03090 (noneLeft _)))))))) (by decide +kernel)
theorem n03092 : Solved ⟨7,0x413018110a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03093 : Solved ⟨7,0x423018110a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03094 : Solved ⟨7,0x443018110a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03095 : Solved ⟨7,0x483018110a0907,4,0x1000100000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03097 : Solved ⟨8,0x60503018110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60503018110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03096 : Solved ⟨7,0x503018110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x503018110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03097 (noneLeft _)) (by decide +kernel)
theorem n03098 : Solved ⟨7,0x603018110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x603018110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03091 : Solved ⟨6,0x3018110a0907,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x3018110a0907,5,0x1000101160000000000000000⟩) (includeChild 65 n03092 (includeChild 66 n03093 (includeChild 68 n03094 (includeChild 72 n03095 (includeChild 80 n03096 (includeChild 96 n03098 (noneLeft _))))))) (by decide +kernel)
theorem n03099 : Solved ⟨6,0x4118110a0907,5,0x1000101140000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n03100 : Solved ⟨6,0x4218110a0907,5,0x1000101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n03101 : Solved ⟨6,0x4418110a0907,5,0x1000101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n03102 : Solved ⟨6,0x4818110a0907,5,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n03103 : Solved ⟨6,0x5018110a0907,5,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n03104 : Solved ⟨6,0x6018110a0907,5,0x0⟩ :=
  fork (s:=⟨6,0x6018110a0907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n02863 : Solved ⟨5,0x18110a0907,6,0x1000101160001011600000000⟩ :=
  fork (s:=⟨5,0x18110a0907,6,0x1000101160001011600000000⟩) (includeChild 33 n02864 (includeChild 34 n02952 (includeChild 36 n03022 (includeChild 40 n03075 (includeChild 48 n03091 (includeChild 65 n03099 (includeChild 66 n03100 (includeChild 68 n03101 (includeChild 72 n03102 (includeChild 80 n03103 (includeChild 96 n03104 (noneLeft _)))))))))))) (by decide +kernel)
theorem n03106 : Solved ⟨6,0x2221110a0907,5,0x1000101160001011000000000⟩ :=
  smaller 0x354210 0x6453210 4 (by decide +kernel)
theorem n03107 : Solved ⟨6,0x2421110a0907,5,0x1000101160001010000000000⟩ :=
  smaller 0x354210 0x6453210 4 (by decide +kernel)
theorem n03108 : Solved ⟨6,0x2821110a0907,5,0x1000101160001000000000000⟩ :=
  smaller 0x354210 0x6453210 4 (by decide +kernel)
theorem n03110 : Solved ⟨7,0x413021110a0907,4,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n03112 : Solved ⟨8,0x44423021110a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x54376120 0x5463201 4 (by decide +kernel)
theorem n03113 : Solved ⟨8,0x48423021110a0907,3,0x1000100000000000000000000⟩ :=
  smaller 0x54376120 0x5463201 4 (by decide +kernel)
theorem n03115 : Solved ⟨9,0x6050423021110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050423021110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03114 : Solved ⟨8,0x50423021110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50423021110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03115 (noneLeft _)) (by decide +kernel)
theorem n03116 : Solved ⟨8,0x60423021110a0907,3,0x0⟩ :=
  smaller 0x76534210 0x6453210 7 (by decide +kernel)
theorem n03111 : Solved ⟨7,0x423021110a0907,4,0x1000101100000000000000000⟩ :=
  fork (s:=⟨7,0x423021110a0907,4,0x1000101100000000000000000⟩) (includeChild 68 n03112 (includeChild 72 n03113 (includeChild 80 n03114 (includeChild 96 n03116 (noneLeft _))))) (by decide +kernel)
theorem n03120 : Solved ⟨10,0x605048443021110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048443021110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03119 : Solved ⟨9,0x5048443021110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048443021110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n03120 (noneLeft _)) (by decide +kernel)
theorem n03121 : Solved ⟨9,0x6048443021110a0907,2,0x0⟩ :=
  smaller 0x876534210 0x6453210 8 (by decide +kernel)
theorem n03118 : Solved ⟨8,0x48443021110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48443021110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n03119 (includeChild 96 n03121 (noneLeft _))) (by decide +kernel)
theorem n03123 : Solved ⟨9,0x6050443021110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050443021110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03122 : Solved ⟨8,0x50443021110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50443021110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03123 (noneLeft _)) (by decide +kernel)
theorem n03124 : Solved ⟨8,0x60443021110a0907,3,0x0⟩ :=
  smaller 0x76534210 0x6453210 7 (by decide +kernel)
theorem n03117 : Solved ⟨7,0x443021110a0907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x443021110a0907,4,0x1000101000000000000000000⟩) (includeChild 72 n03118 (includeChild 80 n03122 (includeChild 96 n03124 (noneLeft _)))) (by decide +kernel)
theorem n03127 : Solved ⟨9,0x6050483021110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050483021110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03126 : Solved ⟨8,0x50483021110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50483021110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03127 (noneLeft _)) (by decide +kernel)
theorem n03128 : Solved ⟨8,0x60483021110a0907,3,0x0⟩ :=
  smaller 0x76534210 0x6453210 7 (by decide +kernel)
theorem n03125 : Solved ⟨7,0x483021110a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x483021110a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n03126 (includeChild 96 n03128 (noneLeft _))) (by decide +kernel)
theorem n03130 : Solved ⟨8,0x60503021110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60503021110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03129 : Solved ⟨7,0x503021110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x503021110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03130 (noneLeft _)) (by decide +kernel)
theorem n03131 : Solved ⟨7,0x603021110a0907,4,0x0⟩ :=
  smaller 0x6534210 0x6453210 6 (by decide +kernel)
theorem n03109 : Solved ⟨6,0x3021110a0907,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x3021110a0907,5,0x1000101160000000000000000⟩) (includeChild 65 n03110 (includeChild 66 n03111 (includeChild 68 n03117 (includeChild 72 n03125 (includeChild 80 n03129 (includeChild 96 n03131 (noneLeft _))))))) (by decide +kernel)
theorem n03132 : Solved ⟨6,0x4121110a0907,5,0x1000101140000000000000000⟩ :=
  overfull 0 (by decide +kernel)
theorem n03134 : Solved ⟨7,0x444221110a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x4365120 0x5463201 4 (by decide +kernel)
theorem n03135 : Solved ⟨7,0x484221110a0907,4,0x1000100000000000000000000⟩ :=
  smaller 0x4365120 0x5463201 4 (by decide +kernel)
theorem n03137 : Solved ⟨8,0x60504221110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60504221110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03136 : Solved ⟨7,0x504221110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504221110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03137 (noneLeft _)) (by decide +kernel)
theorem n03138 : Solved ⟨7,0x604221110a0907,4,0x0⟩ :=
  smaller 0x6534210 0x6453210 6 (by decide +kernel)
theorem n03133 : Solved ⟨6,0x4221110a0907,5,0x1000101100000000000000000⟩ :=
  fork (s:=⟨6,0x4221110a0907,5,0x1000101100000000000000000⟩) (includeChild 68 n03134 (includeChild 72 n03135 (includeChild 80 n03136 (includeChild 96 n03138 (noneLeft _))))) (by decide +kernel)
theorem n03142 : Solved ⟨9,0x6050484421110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050484421110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03141 : Solved ⟨8,0x50484421110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50484421110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03142 (noneLeft _)) (by decide +kernel)
theorem n03143 : Solved ⟨8,0x60484421110a0907,3,0x0⟩ :=
  smaller 0x76534210 0x6453210 7 (by decide +kernel)
theorem n03140 : Solved ⟨7,0x484421110a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484421110a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n03141 (includeChild 96 n03143 (noneLeft _))) (by decide +kernel)
theorem n03145 : Solved ⟨8,0x60504421110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60504421110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03144 : Solved ⟨7,0x504421110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504421110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03145 (noneLeft _)) (by decide +kernel)
theorem n03146 : Solved ⟨7,0x604421110a0907,4,0x0⟩ :=
  smaller 0x6534210 0x6453210 6 (by decide +kernel)
theorem n03139 : Solved ⟨6,0x4421110a0907,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x4421110a0907,5,0x1000101000000000000000000⟩) (includeChild 72 n03140 (includeChild 80 n03144 (includeChild 96 n03146 (noneLeft _)))) (by decide +kernel)
theorem n03149 : Solved ⟨8,0x60504821110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60504821110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03148 : Solved ⟨7,0x504821110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504821110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03149 (noneLeft _)) (by decide +kernel)
theorem n03150 : Solved ⟨7,0x604821110a0907,4,0x0⟩ :=
  smaller 0x6534210 0x6453210 6 (by decide +kernel)
theorem n03147 : Solved ⟨6,0x4821110a0907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x4821110a0907,5,0x1000100000000000000000000⟩) (includeChild 80 n03148 (includeChild 96 n03150 (noneLeft _))) (by decide +kernel)
theorem n03152 : Solved ⟨7,0x605021110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x605021110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03151 : Solved ⟨6,0x5021110a0907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5021110a0907,5,0x1000000000000000000000000⟩) (includeChild 96 n03152 (noneLeft _)) (by decide +kernel)
theorem n03153 : Solved ⟨6,0x6021110a0907,5,0x0⟩ :=
  smaller 0x534210 0x6453210 5 (by decide +kernel)
theorem n03105 : Solved ⟨5,0x21110a0907,6,0x1000101160001011400000000⟩ :=
  fork (s:=⟨5,0x21110a0907,6,0x1000101160001011400000000⟩) (includeChild 34 n03106 (includeChild 36 n03107 (includeChild 40 n03108 (includeChild 48 n03109 (includeChild 65 n03132 (includeChild 66 n03133 (includeChild 68 n03139 (includeChild 72 n03147 (includeChild 80 n03151 (includeChild 96 n03153 (noneLeft _))))))))))) (by decide +kernel)
theorem n03155 : Solved ⟨6,0x2422110a0907,5,0x1000101160001010000000000⟩ :=
  smaller 0x354120 0x6453201 4 (by decide +kernel)
theorem n03156 : Solved ⟨6,0x2822110a0907,5,0x1000101160001000000000000⟩ :=
  smaller 0x354120 0x6453201 4 (by decide +kernel)
theorem n03158 : Solved ⟨7,0x413022110a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03159 : Solved ⟨7,0x423022110a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x6534120 0x6453201 6 (by decide +kernel)
theorem n03163 : Solved ⟨10,0x605048443022110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048443022110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03162 : Solved ⟨9,0x5048443022110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048443022110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n03163 (noneLeft _)) (by decide +kernel)
theorem n03164 : Solved ⟨9,0x6048443022110a0907,2,0x0⟩ :=
  smaller 0x876534120 0x6453201 8 (by decide +kernel)
theorem n03161 : Solved ⟨8,0x48443022110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48443022110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n03162 (includeChild 96 n03164 (noneLeft _))) (by decide +kernel)
theorem n03166 : Solved ⟨9,0x6050443022110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050443022110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03165 : Solved ⟨8,0x50443022110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50443022110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03166 (noneLeft _)) (by decide +kernel)
theorem n03167 : Solved ⟨8,0x60443022110a0907,3,0x0⟩ :=
  smaller 0x76534120 0x6453201 7 (by decide +kernel)
theorem n03160 : Solved ⟨7,0x443022110a0907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x443022110a0907,4,0x1000101000000000000000000⟩) (includeChild 72 n03161 (includeChild 80 n03165 (includeChild 96 n03167 (noneLeft _)))) (by decide +kernel)
theorem n03170 : Solved ⟨9,0x6050483022110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050483022110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03169 : Solved ⟨8,0x50483022110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50483022110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03170 (noneLeft _)) (by decide +kernel)
theorem n03171 : Solved ⟨8,0x60483022110a0907,3,0x0⟩ :=
  smaller 0x76534120 0x6453201 7 (by decide +kernel)
theorem n03168 : Solved ⟨7,0x483022110a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x483022110a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n03169 (includeChild 96 n03171 (noneLeft _))) (by decide +kernel)
theorem n03173 : Solved ⟨8,0x60503022110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60503022110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03172 : Solved ⟨7,0x503022110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x503022110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03173 (noneLeft _)) (by decide +kernel)
theorem n03174 : Solved ⟨7,0x603022110a0907,4,0x0⟩ :=
  smaller 0x6534120 0x6453201 6 (by decide +kernel)
theorem n03157 : Solved ⟨6,0x3022110a0907,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x3022110a0907,5,0x1000101160000000000000000⟩) (includeChild 65 n03158 (includeChild 66 n03159 (includeChild 68 n03160 (includeChild 72 n03168 (includeChild 80 n03172 (includeChild 96 n03174 (noneLeft _))))))) (by decide +kernel)
theorem n03175 : Solved ⟨6,0x4122110a0907,5,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03176 : Solved ⟨6,0x4222110a0907,5,0x1000101100000000000000000⟩ :=
  smaller 0x534120 0x6453201 5 (by decide +kernel)
theorem n03180 : Solved ⟨9,0x6050484422110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050484422110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03179 : Solved ⟨8,0x50484422110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50484422110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03180 (noneLeft _)) (by decide +kernel)
theorem n03181 : Solved ⟨8,0x60484422110a0907,3,0x0⟩ :=
  smaller 0x76534120 0x6453201 7 (by decide +kernel)
theorem n03178 : Solved ⟨7,0x484422110a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x484422110a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n03179 (includeChild 96 n03181 (noneLeft _))) (by decide +kernel)
theorem n03183 : Solved ⟨8,0x60504422110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60504422110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03182 : Solved ⟨7,0x504422110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504422110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03183 (noneLeft _)) (by decide +kernel)
theorem n03184 : Solved ⟨7,0x604422110a0907,4,0x0⟩ :=
  smaller 0x6534120 0x6453201 6 (by decide +kernel)
theorem n03177 : Solved ⟨6,0x4422110a0907,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x4422110a0907,5,0x1000101000000000000000000⟩) (includeChild 72 n03178 (includeChild 80 n03182 (includeChild 96 n03184 (noneLeft _)))) (by decide +kernel)
theorem n03187 : Solved ⟨8,0x60504822110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60504822110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03186 : Solved ⟨7,0x504822110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504822110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03187 (noneLeft _)) (by decide +kernel)
theorem n03188 : Solved ⟨7,0x604822110a0907,4,0x0⟩ :=
  smaller 0x6534120 0x6453201 6 (by decide +kernel)
theorem n03185 : Solved ⟨6,0x4822110a0907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x4822110a0907,5,0x1000100000000000000000000⟩) (includeChild 80 n03186 (includeChild 96 n03188 (noneLeft _))) (by decide +kernel)
theorem n03190 : Solved ⟨7,0x605022110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x605022110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03189 : Solved ⟨6,0x5022110a0907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5022110a0907,5,0x1000000000000000000000000⟩) (includeChild 96 n03190 (noneLeft _)) (by decide +kernel)
theorem n03191 : Solved ⟨6,0x6022110a0907,5,0x0⟩ :=
  smaller 0x534120 0x6453201 5 (by decide +kernel)
theorem n03154 : Solved ⟨5,0x22110a0907,6,0x1000101160001011000000000⟩ :=
  fork (s:=⟨5,0x22110a0907,6,0x1000101160001011000000000⟩) (includeChild 36 n03155 (includeChild 40 n03156 (includeChild 48 n03157 (includeChild 65 n03175 (includeChild 66 n03176 (includeChild 68 n03177 (includeChild 72 n03185 (includeChild 80 n03189 (includeChild 96 n03191 (noneLeft _)))))))))) (by decide +kernel)
theorem n03195 : Solved ⟨8,0x41302824110a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65473210 0x5643210 4 (by decide +kernel)
theorem n03196 : Solved ⟨8,0x42302824110a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x65473210 0x5643210 4 (by decide +kernel)
theorem n03200 : Solved ⟨11,0x60504844302824110a0907,0,0x0⟩ :=
  identify 934 0xdcfeb2369471a580 0x1420563 (by decide +kernel)
theorem n03199 : Solved ⟨10,0x504844302824110a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504844302824110a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n03200 (noneLeft _)) (by decide +kernel)
theorem n03201 : Solved ⟨10,0x604844302824110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x604844302824110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03198 : Solved ⟨9,0x4844302824110a0907,2,0x1000100000000000000000000⟩ :=
  fork (s:=⟨9,0x4844302824110a0907,2,0x1000100000000000000000000⟩) (includeChild 80 n03199 (includeChild 96 n03201 (noneLeft _))) (by decide +kernel)
theorem n03203 : Solved ⟨10,0x605044302824110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605044302824110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03202 : Solved ⟨9,0x5044302824110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044302824110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n03203 (noneLeft _)) (by decide +kernel)
theorem n03204 : Solved ⟨9,0x6044302824110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6044302824110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03197 : Solved ⟨8,0x44302824110a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44302824110a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n03198 (includeChild 80 n03202 (includeChild 96 n03204 (noneLeft _)))) (by decide +kernel)
theorem n03207 : Solved ⟨10,0x605048302824110a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048302824110a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03206 : Solved ⟨9,0x5048302824110a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048302824110a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n03207 (noneLeft _)) (by decide +kernel)
theorem n03208 : Solved ⟨9,0x6048302824110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048302824110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03205 : Solved ⟨8,0x48302824110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48302824110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n03206 (includeChild 96 n03208 (noneLeft _))) (by decide +kernel)
theorem n03210 : Solved ⟨9,0x6050302824110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050302824110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03209 : Solved ⟨8,0x50302824110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50302824110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03210 (noneLeft _)) (by decide +kernel)
theorem n03211 : Solved ⟨8,0x60302824110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60302824110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03194 : Solved ⟨7,0x302824110a0907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x302824110a0907,4,0x1000101160000000000000000⟩) (includeChild 65 n03195 (includeChild 66 n03196 (includeChild 68 n03197 (includeChild 72 n03205 (includeChild 80 n03209 (includeChild 96 n03211 (noneLeft _))))))) (by decide +kernel)
theorem n03212 : Solved ⟨7,0x412824110a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03213 : Solved ⟨7,0x422824110a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03216 : Solved ⟨9,0x5048442824110a0907,2,0x1000000000000000000000000⟩ :=
  smaller 0x548763210 0x5643210 6 (by decide +kernel)
theorem n03217 : Solved ⟨9,0x6048442824110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048442824110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03215 : Solved ⟨8,0x48442824110a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48442824110a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n03216 (includeChild 96 n03217 (noneLeft _))) (by decide +kernel)
theorem n03219 : Solved ⟨9,0x6050442824110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050442824110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03218 : Solved ⟨8,0x50442824110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50442824110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03219 (noneLeft _)) (by decide +kernel)
theorem n03220 : Solved ⟨8,0x60442824110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60442824110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03214 : Solved ⟨7,0x442824110a0907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x442824110a0907,4,0x1000101000000000000000000⟩) (includeChild 72 n03215 (includeChild 80 n03218 (includeChild 96 n03220 (noneLeft _)))) (by decide +kernel)
theorem n03223 : Solved ⟨9,0x6050482824110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050482824110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03222 : Solved ⟨8,0x50482824110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50482824110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03223 (noneLeft _)) (by decide +kernel)
theorem n03224 : Solved ⟨8,0x60482824110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60482824110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03221 : Solved ⟨7,0x482824110a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x482824110a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n03222 (includeChild 96 n03224 (noneLeft _))) (by decide +kernel)
theorem n03226 : Solved ⟨8,0x60502824110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60502824110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03225 : Solved ⟨7,0x502824110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x502824110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03226 (noneLeft _)) (by decide +kernel)
theorem n03227 : Solved ⟨7,0x602824110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x602824110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03193 : Solved ⟨6,0x2824110a0907,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x2824110a0907,5,0x1000101160001000000000000⟩) (includeChild 48 n03194 (includeChild 65 n03212 (includeChild 66 n03213 (includeChild 68 n03214 (includeChild 72 n03221 (includeChild 80 n03225 (includeChild 96 n03227 (noneLeft _)))))))) (by decide +kernel)
theorem n03229 : Solved ⟨7,0x413024110a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03230 : Solved ⟨7,0x423024110a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03232 : Solved ⟨8,0x48443024110a0907,3,0x1000100000000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n03234 : Solved ⟨9,0x6050443024110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050443024110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03233 : Solved ⟨8,0x50443024110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50443024110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03234 (noneLeft _)) (by decide +kernel)
theorem n03235 : Solved ⟨8,0x60443024110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60443024110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03231 : Solved ⟨7,0x443024110a0907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x443024110a0907,4,0x1000101000000000000000000⟩) (includeChild 72 n03232 (includeChild 80 n03233 (includeChild 96 n03235 (noneLeft _)))) (by decide +kernel)
theorem n03238 : Solved ⟨9,0x6050483024110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050483024110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03237 : Solved ⟨8,0x50483024110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50483024110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03238 (noneLeft _)) (by decide +kernel)
theorem n03239 : Solved ⟨8,0x60483024110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60483024110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03236 : Solved ⟨7,0x483024110a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x483024110a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n03237 (includeChild 96 n03239 (noneLeft _))) (by decide +kernel)
theorem n03241 : Solved ⟨8,0x60503024110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60503024110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03240 : Solved ⟨7,0x503024110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x503024110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03241 (noneLeft _)) (by decide +kernel)
theorem n03242 : Solved ⟨7,0x603024110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x603024110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03228 : Solved ⟨6,0x3024110a0907,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x3024110a0907,5,0x1000101160000000000000000⟩) (includeChild 65 n03229 (includeChild 66 n03230 (includeChild 68 n03231 (includeChild 72 n03236 (includeChild 80 n03240 (includeChild 96 n03242 (noneLeft _))))))) (by decide +kernel)
theorem n03243 : Solved ⟨6,0x4124110a0907,5,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03244 : Solved ⟨6,0x4224110a0907,5,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03246 : Solved ⟨7,0x484424110a0907,4,0x1000100000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n03247 : Solved ⟨7,0x504424110a0907,4,0x1000000000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n03248 : Solved ⟨7,0x604424110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x604424110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03245 : Solved ⟨6,0x4424110a0907,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x4424110a0907,5,0x1000101000000000000000000⟩) (includeChild 72 n03246 (includeChild 80 n03247 (includeChild 96 n03248 (noneLeft _)))) (by decide +kernel)
theorem n03251 : Solved ⟨8,0x60504824110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60504824110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03250 : Solved ⟨7,0x504824110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504824110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03251 (noneLeft _)) (by decide +kernel)
theorem n03252 : Solved ⟨7,0x604824110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x604824110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03249 : Solved ⟨6,0x4824110a0907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x4824110a0907,5,0x1000100000000000000000000⟩) (includeChild 80 n03250 (includeChild 96 n03252 (noneLeft _))) (by decide +kernel)
theorem n03254 : Solved ⟨7,0x605024110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x605024110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03253 : Solved ⟨6,0x5024110a0907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5024110a0907,5,0x1000000000000000000000000⟩) (includeChild 96 n03254 (noneLeft _)) (by decide +kernel)
theorem n03255 : Solved ⟨6,0x6024110a0907,5,0x0⟩ :=
  fork (s:=⟨6,0x6024110a0907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03192 : Solved ⟨5,0x24110a0907,6,0x1000101160001010000000000⟩ :=
  fork (s:=⟨5,0x24110a0907,6,0x1000101160001010000000000⟩) (includeChild 40 n03193 (includeChild 48 n03228 (includeChild 65 n03243 (includeChild 66 n03244 (includeChild 68 n03245 (includeChild 72 n03249 (includeChild 80 n03253 (includeChild 96 n03255 (noneLeft _))))))))) (by decide +kernel)
theorem n03258 : Solved ⟨7,0x413028110a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03259 : Solved ⟨7,0x423028110a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03260 : Solved ⟨7,0x443028110a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03263 : Solved ⟨9,0x6050483028110a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050483028110a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03262 : Solved ⟨8,0x50483028110a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50483028110a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03263 (noneLeft _)) (by decide +kernel)
theorem n03264 : Solved ⟨8,0x60483028110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60483028110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03261 : Solved ⟨7,0x483028110a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x483028110a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n03262 (includeChild 96 n03264 (noneLeft _))) (by decide +kernel)
theorem n03266 : Solved ⟨8,0x60503028110a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60503028110a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03265 : Solved ⟨7,0x503028110a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x503028110a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03266 (noneLeft _)) (by decide +kernel)
theorem n03267 : Solved ⟨7,0x603028110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x603028110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03257 : Solved ⟨6,0x3028110a0907,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x3028110a0907,5,0x1000101160000000000000000⟩) (includeChild 65 n03258 (includeChild 66 n03259 (includeChild 68 n03260 (includeChild 72 n03261 (includeChild 80 n03265 (includeChild 96 n03267 (noneLeft _))))))) (by decide +kernel)
theorem n03268 : Solved ⟨6,0x4128110a0907,5,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03269 : Solved ⟨6,0x4228110a0907,5,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03270 : Solved ⟨6,0x4428110a0907,5,0x1000101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03272 : Solved ⟨7,0x504828110a0907,4,0x1000000000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n03273 : Solved ⟨7,0x604828110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x604828110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03271 : Solved ⟨6,0x4828110a0907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x4828110a0907,5,0x1000100000000000000000000⟩) (includeChild 80 n03272 (includeChild 96 n03273 (noneLeft _))) (by decide +kernel)
theorem n03275 : Solved ⟨7,0x605028110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x605028110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03274 : Solved ⟨6,0x5028110a0907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5028110a0907,5,0x1000000000000000000000000⟩) (includeChild 96 n03275 (noneLeft _)) (by decide +kernel)
theorem n03276 : Solved ⟨6,0x6028110a0907,5,0x0⟩ :=
  fork (s:=⟨6,0x6028110a0907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03256 : Solved ⟨5,0x28110a0907,6,0x1000101160001000000000000⟩ :=
  fork (s:=⟨5,0x28110a0907,6,0x1000101160001000000000000⟩) (includeChild 48 n03257 (includeChild 65 n03268 (includeChild 66 n03269 (includeChild 68 n03270 (includeChild 72 n03271 (includeChild 80 n03274 (includeChild 96 n03276 (noneLeft _)))))))) (by decide +kernel)
theorem n03278 : Solved ⟨6,0x4130110a0907,5,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03279 : Solved ⟨6,0x4230110a0907,5,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03280 : Solved ⟨6,0x4430110a0907,5,0x1000101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03281 : Solved ⟨6,0x4830110a0907,5,0x1000100000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03283 : Solved ⟨7,0x605030110a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x605030110a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03282 : Solved ⟨6,0x5030110a0907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5030110a0907,5,0x1000000000000000000000000⟩) (includeChild 96 n03283 (noneLeft _)) (by decide +kernel)
theorem n03284 : Solved ⟨6,0x6030110a0907,5,0x0⟩ :=
  fork (s:=⟨6,0x6030110a0907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03277 : Solved ⟨5,0x30110a0907,6,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x30110a0907,6,0x1000101160000000000000000⟩) (includeChild 65 n03278 (includeChild 66 n03279 (includeChild 68 n03280 (includeChild 72 n03281 (includeChild 80 n03282 (includeChild 96 n03284 (noneLeft _))))))) (by decide +kernel)
theorem n03285 : Solved ⟨5,0x41110a0907,6,0x1000101140000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03286 : Solved ⟨5,0x42110a0907,6,0x1000101100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03287 : Solved ⟨5,0x44110a0907,6,0x1000101000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03288 : Solved ⟨5,0x48110a0907,6,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03289 : Solved ⟨5,0x50110a0907,6,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03290 : Solved ⟨5,0x60110a0907,6,0x0⟩ :=
  fork (s:=⟨5,0x60110a0907,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03291 : Solved ⟨4,0x120a0907,7,0x1000101160001011601100000⟩ :=
  smaller 0x3120 0x6543201 3 (by decide +kernel)
end Prism.Frontier
end

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Prism.Frontier
theorem n03294 : Solved ⟨6,0x2118140a0907,5,0x1000101160001011400000000⟩ :=
  smaller 0x435210 0x6453210 3 (by decide +kernel)
theorem n03295 : Solved ⟨6,0x2218140a0907,5,0x1000101160001011000000000⟩ :=
  smaller 0x435210 0x6453210 3 (by decide +kernel)
theorem n03299 : Solved ⟨9,0x4130282418140a0907,2,0x1000101140000000000000000⟩ :=
  smaller 0x765843210 0x5643210 5 (by decide +kernel)
theorem n03300 : Solved ⟨9,0x4230282418140a0907,2,0x1000101100000000000000000⟩ :=
  smaller 0x765843210 0x5643210 5 (by decide +kernel)
theorem n03302 : Solved ⟨10,0x484430282418140a0907,1,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n03304 : Solved ⟨11,0x60504430282418140a0907,0,0x0⟩ :=
  identify 978 0xedcbf21a98765430 0x1065432 (by decide +kernel)
theorem n03303 : Solved ⟨10,0x504430282418140a0907,1,0x1000000000000000000000000⟩ :=
  fork (s:=⟨10,0x504430282418140a0907,1,0x1000000000000000000000000⟩) (includeChild 96 n03304 (noneLeft _)) (by decide +kernel)
theorem n03305 : Solved ⟨10,0x604430282418140a0907,1,0x0⟩ :=
  smaller 0x9874365210 0x6453210 9 (by decide +kernel)
theorem n03301 : Solved ⟨9,0x4430282418140a0907,2,0x1000101000000000000000000⟩ :=
  fork (s:=⟨9,0x4430282418140a0907,2,0x1000101000000000000000000⟩) (includeChild 72 n03302 (includeChild 80 n03303 (includeChild 96 n03305 (noneLeft _)))) (by decide +kernel)
theorem n03306 : Solved ⟨9,0x4830282418140a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n03308 : Solved ⟨10,0x605030282418140a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605030282418140a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03307 : Solved ⟨9,0x5030282418140a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5030282418140a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n03308 (noneLeft _)) (by decide +kernel)
theorem n03309 : Solved ⟨9,0x6030282418140a0907,2,0x0⟩ :=
  smaller 0x874365210 0x6453210 8 (by decide +kernel)
theorem n03298 : Solved ⟨8,0x30282418140a0907,3,0x1000101160000000000000000⟩ :=
  fork (s:=⟨8,0x30282418140a0907,3,0x1000101160000000000000000⟩) (includeChild 65 n03299 (includeChild 66 n03300 (includeChild 68 n03301 (includeChild 72 n03306 (includeChild 80 n03307 (includeChild 96 n03309 (noneLeft _))))))) (by decide +kernel)
theorem n03310 : Solved ⟨8,0x41282418140a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n03311 : Solved ⟨8,0x42282418140a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n03313 : Solved ⟨9,0x4844282418140a0907,2,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n03315 : Solved ⟨10,0x605044282418140a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605044282418140a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03314 : Solved ⟨9,0x5044282418140a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044282418140a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n03315 (noneLeft _)) (by decide +kernel)
theorem n03316 : Solved ⟨9,0x6044282418140a0907,2,0x0⟩ :=
  smaller 0x874365210 0x6453210 8 (by decide +kernel)
theorem n03312 : Solved ⟨8,0x44282418140a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44282418140a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n03313 (includeChild 80 n03314 (includeChild 96 n03316 (noneLeft _)))) (by decide +kernel)
theorem n03317 : Solved ⟨8,0x48282418140a0907,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n03319 : Solved ⟨9,0x6050282418140a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050282418140a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03318 : Solved ⟨8,0x50282418140a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50282418140a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03319 (noneLeft _)) (by decide +kernel)
theorem n03320 : Solved ⟨8,0x60282418140a0907,3,0x0⟩ :=
  smaller 0x74365210 0x6453210 7 (by decide +kernel)
theorem n03297 : Solved ⟨7,0x282418140a0907,4,0x1000101160001000000000000⟩ :=
  fork (s:=⟨7,0x282418140a0907,4,0x1000101160001000000000000⟩) (includeChild 48 n03298 (includeChild 65 n03310 (includeChild 66 n03311 (includeChild 68 n03312 (includeChild 72 n03317 (includeChild 80 n03318 (includeChild 96 n03320 (noneLeft _)))))))) (by decide +kernel)
theorem n03322 : Solved ⟨8,0x41302418140a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n03323 : Solved ⟨8,0x42302418140a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n03325 : Solved ⟨9,0x4844302418140a0907,2,0x1000100000000000000000000⟩ :=
  smaller 0x658743210 0x5643210 6 (by decide +kernel)
theorem n03327 : Solved ⟨10,0x605044302418140a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605044302418140a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03326 : Solved ⟨9,0x5044302418140a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5044302418140a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n03327 (noneLeft _)) (by decide +kernel)
theorem n03328 : Solved ⟨9,0x6044302418140a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6044302418140a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03324 : Solved ⟨8,0x44302418140a0907,3,0x1000101000000000000000000⟩ :=
  fork (s:=⟨8,0x44302418140a0907,3,0x1000101000000000000000000⟩) (includeChild 72 n03325 (includeChild 80 n03326 (includeChild 96 n03328 (noneLeft _)))) (by decide +kernel)
theorem n03331 : Solved ⟨10,0x605048302418140a0907,1,0x0⟩ :=
  fork (s:=⟨10,0x605048302418140a0907,1,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03330 : Solved ⟨9,0x5048302418140a0907,2,0x1000000000000000000000000⟩ :=
  fork (s:=⟨9,0x5048302418140a0907,2,0x1000000000000000000000000⟩) (includeChild 96 n03331 (noneLeft _)) (by decide +kernel)
theorem n03332 : Solved ⟨9,0x6048302418140a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6048302418140a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03329 : Solved ⟨8,0x48302418140a0907,3,0x1000100000000000000000000⟩ :=
  fork (s:=⟨8,0x48302418140a0907,3,0x1000100000000000000000000⟩) (includeChild 80 n03330 (includeChild 96 n03332 (noneLeft _))) (by decide +kernel)
theorem n03334 : Solved ⟨9,0x6050302418140a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050302418140a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03333 : Solved ⟨8,0x50302418140a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50302418140a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03334 (noneLeft _)) (by decide +kernel)
theorem n03335 : Solved ⟨8,0x60302418140a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60302418140a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03321 : Solved ⟨7,0x302418140a0907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x302418140a0907,4,0x1000101160000000000000000⟩) (includeChild 65 n03322 (includeChild 66 n03323 (includeChild 68 n03324 (includeChild 72 n03329 (includeChild 80 n03333 (includeChild 96 n03335 (noneLeft _))))))) (by decide +kernel)
theorem n03336 : Solved ⟨7,0x412418140a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03337 : Solved ⟨7,0x422418140a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03339 : Solved ⟨8,0x48442418140a0907,3,0x1000100000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n03340 : Solved ⟨8,0x50442418140a0907,3,0x1000000000000000000000000⟩ :=
  smaller 0x57643210 0x5643210 6 (by decide +kernel)
theorem n03341 : Solved ⟨8,0x60442418140a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60442418140a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03338 : Solved ⟨7,0x442418140a0907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x442418140a0907,4,0x1000101000000000000000000⟩) (includeChild 72 n03339 (includeChild 80 n03340 (includeChild 96 n03341 (noneLeft _)))) (by decide +kernel)
theorem n03344 : Solved ⟨9,0x6050482418140a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050482418140a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03343 : Solved ⟨8,0x50482418140a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50482418140a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03344 (noneLeft _)) (by decide +kernel)
theorem n03345 : Solved ⟨8,0x60482418140a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60482418140a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03342 : Solved ⟨7,0x482418140a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x482418140a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n03343 (includeChild 96 n03345 (noneLeft _))) (by decide +kernel)
theorem n03347 : Solved ⟨8,0x60502418140a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60502418140a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03346 : Solved ⟨7,0x502418140a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x502418140a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03347 (noneLeft _)) (by decide +kernel)
theorem n03348 : Solved ⟨7,0x602418140a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x602418140a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03296 : Solved ⟨6,0x2418140a0907,5,0x1000101160001010000000000⟩ :=
  fork (s:=⟨6,0x2418140a0907,5,0x1000101160001010000000000⟩) (includeChild 40 n03297 (includeChild 48 n03321 (includeChild 65 n03336 (includeChild 66 n03337 (includeChild 68 n03338 (includeChild 72 n03342 (includeChild 80 n03346 (includeChild 96 n03348 (noneLeft _))))))))) (by decide +kernel)
theorem n03351 : Solved ⟨8,0x41302818140a0907,3,0x1000101140000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n03352 : Solved ⟨8,0x42302818140a0907,3,0x1000101100000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n03353 : Solved ⟨8,0x44302818140a0907,3,0x1000101000000000000000000⟩ :=
  smaller 0x65743210 0x5643210 5 (by decide +kernel)
theorem n03354 : Solved ⟨8,0x48302818140a0907,3,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n03356 : Solved ⟨9,0x6050302818140a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050302818140a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03355 : Solved ⟨8,0x50302818140a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50302818140a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03356 (noneLeft _)) (by decide +kernel)
theorem n03357 : Solved ⟨8,0x60302818140a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60302818140a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03350 : Solved ⟨7,0x302818140a0907,4,0x1000101160000000000000000⟩ :=
  fork (s:=⟨7,0x302818140a0907,4,0x1000101160000000000000000⟩) (includeChild 65 n03351 (includeChild 66 n03352 (includeChild 68 n03353 (includeChild 72 n03354 (includeChild 80 n03355 (includeChild 96 n03357 (noneLeft _))))))) (by decide +kernel)
theorem n03358 : Solved ⟨7,0x412818140a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03359 : Solved ⟨7,0x422818140a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03360 : Solved ⟨7,0x442818140a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03361 : Solved ⟨7,0x482818140a0907,4,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n03363 : Solved ⟨8,0x60502818140a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60502818140a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03362 : Solved ⟨7,0x502818140a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x502818140a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03363 (noneLeft _)) (by decide +kernel)
theorem n03364 : Solved ⟨7,0x602818140a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x602818140a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03349 : Solved ⟨6,0x2818140a0907,5,0x1000101160001000000000000⟩ :=
  fork (s:=⟨6,0x2818140a0907,5,0x1000101160001000000000000⟩) (includeChild 48 n03350 (includeChild 65 n03358 (includeChild 66 n03359 (includeChild 68 n03360 (includeChild 72 n03361 (includeChild 80 n03362 (includeChild 96 n03364 (noneLeft _)))))))) (by decide +kernel)
theorem n03366 : Solved ⟨7,0x413018140a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03367 : Solved ⟨7,0x423018140a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03368 : Solved ⟨7,0x443018140a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03369 : Solved ⟨7,0x483018140a0907,4,0x1000100000000000000000000⟩ :=
  smaller 0x5643210 0x5643210 5 (by decide +kernel)
theorem n03371 : Solved ⟨8,0x60503018140a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60503018140a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03370 : Solved ⟨7,0x503018140a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x503018140a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03371 (noneLeft _)) (by decide +kernel)
theorem n03372 : Solved ⟨7,0x603018140a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x603018140a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03365 : Solved ⟨6,0x3018140a0907,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x3018140a0907,5,0x1000101160000000000000000⟩) (includeChild 65 n03366 (includeChild 66 n03367 (includeChild 68 n03368 (includeChild 72 n03369 (includeChild 80 n03370 (includeChild 96 n03372 (noneLeft _))))))) (by decide +kernel)
theorem n03373 : Solved ⟨6,0x4118140a0907,5,0x1000101140000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n03374 : Solved ⟨6,0x4218140a0907,5,0x1000101100000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n03375 : Solved ⟨6,0x4418140a0907,5,0x1000101000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n03376 : Solved ⟨6,0x4818140a0907,5,0x1000100000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n03377 : Solved ⟨6,0x5018140a0907,5,0x1000000000000000000000000⟩ :=
  smaller 0x543210 0x5643210 5 (by decide +kernel)
theorem n03378 : Solved ⟨6,0x6018140a0907,5,0x0⟩ :=
  fork (s:=⟨6,0x6018140a0907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03293 : Solved ⟨5,0x18140a0907,6,0x1000101160001011600000000⟩ :=
  fork (s:=⟨5,0x18140a0907,6,0x1000101160001011600000000⟩) (includeChild 33 n03294 (includeChild 34 n03295 (includeChild 36 n03296 (includeChild 40 n03349 (includeChild 48 n03365 (includeChild 65 n03373 (includeChild 66 n03374 (includeChild 68 n03375 (includeChild 72 n03376 (includeChild 80 n03377 (includeChild 96 n03378 (noneLeft _)))))))))))) (by decide +kernel)
theorem n03379 : Solved ⟨5,0x21140a0907,6,0x1000101160001011400000000⟩ :=
  smaller 0x34210 0x6453210 3 (by decide +kernel)
theorem n03380 : Solved ⟨5,0x22140a0907,6,0x1000101160001011000000000⟩ :=
  smaller 0x34210 0x6453210 3 (by decide +kernel)
theorem n03382 : Solved ⟨6,0x2824140a0907,5,0x1000101160001000000000000⟩ :=
  smaller 0x354210 0x6453210 4 (by decide +kernel)
theorem n03384 : Solved ⟨7,0x413024140a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03385 : Solved ⟨7,0x423024140a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03387 : Solved ⟨8,0x48443024140a0907,3,0x1000100000000000000000000⟩ :=
  smaller 0x54763210 0x5643210 5 (by decide +kernel)
theorem n03389 : Solved ⟨9,0x6050443024140a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050443024140a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03388 : Solved ⟨8,0x50443024140a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50443024140a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03389 (noneLeft _)) (by decide +kernel)
theorem n03390 : Solved ⟨8,0x60443024140a0907,3,0x0⟩ :=
  smaller 0x76534210 0x6453210 7 (by decide +kernel)
theorem n03386 : Solved ⟨7,0x443024140a0907,4,0x1000101000000000000000000⟩ :=
  fork (s:=⟨7,0x443024140a0907,4,0x1000101000000000000000000⟩) (includeChild 72 n03387 (includeChild 80 n03388 (includeChild 96 n03390 (noneLeft _)))) (by decide +kernel)
theorem n03393 : Solved ⟨9,0x6050483024140a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050483024140a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03392 : Solved ⟨8,0x50483024140a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50483024140a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03393 (noneLeft _)) (by decide +kernel)
theorem n03394 : Solved ⟨8,0x60483024140a0907,3,0x0⟩ :=
  smaller 0x76534210 0x6453210 7 (by decide +kernel)
theorem n03391 : Solved ⟨7,0x483024140a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x483024140a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n03392 (includeChild 96 n03394 (noneLeft _))) (by decide +kernel)
theorem n03396 : Solved ⟨8,0x60503024140a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60503024140a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03395 : Solved ⟨7,0x503024140a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x503024140a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03396 (noneLeft _)) (by decide +kernel)
theorem n03397 : Solved ⟨7,0x603024140a0907,4,0x0⟩ :=
  smaller 0x6534210 0x6453210 6 (by decide +kernel)
theorem n03383 : Solved ⟨6,0x3024140a0907,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x3024140a0907,5,0x1000101160000000000000000⟩) (includeChild 65 n03384 (includeChild 66 n03385 (includeChild 68 n03386 (includeChild 72 n03391 (includeChild 80 n03395 (includeChild 96 n03397 (noneLeft _))))))) (by decide +kernel)
theorem n03398 : Solved ⟨6,0x4124140a0907,5,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03399 : Solved ⟨6,0x4224140a0907,5,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03401 : Solved ⟨7,0x484424140a0907,4,0x1000100000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n03402 : Solved ⟨7,0x504424140a0907,4,0x1000000000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n03403 : Solved ⟨7,0x604424140a0907,4,0x0⟩ :=
  smaller 0x6534210 0x6453210 6 (by decide +kernel)
theorem n03400 : Solved ⟨6,0x4424140a0907,5,0x1000101000000000000000000⟩ :=
  fork (s:=⟨6,0x4424140a0907,5,0x1000101000000000000000000⟩) (includeChild 72 n03401 (includeChild 80 n03402 (includeChild 96 n03403 (noneLeft _)))) (by decide +kernel)
theorem n03406 : Solved ⟨8,0x60504824140a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60504824140a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03405 : Solved ⟨7,0x504824140a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x504824140a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03406 (noneLeft _)) (by decide +kernel)
theorem n03407 : Solved ⟨7,0x604824140a0907,4,0x0⟩ :=
  smaller 0x6534210 0x6453210 6 (by decide +kernel)
theorem n03404 : Solved ⟨6,0x4824140a0907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x4824140a0907,5,0x1000100000000000000000000⟩) (includeChild 80 n03405 (includeChild 96 n03407 (noneLeft _))) (by decide +kernel)
theorem n03409 : Solved ⟨7,0x605024140a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x605024140a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03408 : Solved ⟨6,0x5024140a0907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5024140a0907,5,0x1000000000000000000000000⟩) (includeChild 96 n03409 (noneLeft _)) (by decide +kernel)
theorem n03410 : Solved ⟨6,0x6024140a0907,5,0x0⟩ :=
  smaller 0x534210 0x6453210 5 (by decide +kernel)
theorem n03381 : Solved ⟨5,0x24140a0907,6,0x1000101160001010000000000⟩ :=
  fork (s:=⟨5,0x24140a0907,6,0x1000101160001010000000000⟩) (includeChild 40 n03382 (includeChild 48 n03383 (includeChild 65 n03398 (includeChild 66 n03399 (includeChild 68 n03400 (includeChild 72 n03404 (includeChild 80 n03408 (includeChild 96 n03410 (noneLeft _))))))))) (by decide +kernel)
theorem n03413 : Solved ⟨7,0x413028140a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03414 : Solved ⟨7,0x423028140a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03415 : Solved ⟨7,0x443028140a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03418 : Solved ⟨9,0x6050483028140a0907,2,0x0⟩ :=
  fork (s:=⟨9,0x6050483028140a0907,2,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03417 : Solved ⟨8,0x50483028140a0907,3,0x1000000000000000000000000⟩ :=
  fork (s:=⟨8,0x50483028140a0907,3,0x1000000000000000000000000⟩) (includeChild 96 n03418 (noneLeft _)) (by decide +kernel)
theorem n03419 : Solved ⟨8,0x60483028140a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60483028140a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03416 : Solved ⟨7,0x483028140a0907,4,0x1000100000000000000000000⟩ :=
  fork (s:=⟨7,0x483028140a0907,4,0x1000100000000000000000000⟩) (includeChild 80 n03417 (includeChild 96 n03419 (noneLeft _))) (by decide +kernel)
theorem n03421 : Solved ⟨8,0x60503028140a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60503028140a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03420 : Solved ⟨7,0x503028140a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x503028140a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03421 (noneLeft _)) (by decide +kernel)
theorem n03422 : Solved ⟨7,0x603028140a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x603028140a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03412 : Solved ⟨6,0x3028140a0907,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x3028140a0907,5,0x1000101160000000000000000⟩) (includeChild 65 n03413 (includeChild 66 n03414 (includeChild 68 n03415 (includeChild 72 n03416 (includeChild 80 n03420 (includeChild 96 n03422 (noneLeft _))))))) (by decide +kernel)
theorem n03423 : Solved ⟨6,0x4128140a0907,5,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03424 : Solved ⟨6,0x4228140a0907,5,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03425 : Solved ⟨6,0x4428140a0907,5,0x1000101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03427 : Solved ⟨7,0x504828140a0907,4,0x1000000000000000000000000⟩ :=
  smaller 0x4653210 0x5643210 5 (by decide +kernel)
theorem n03428 : Solved ⟨7,0x604828140a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x604828140a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03426 : Solved ⟨6,0x4828140a0907,5,0x1000100000000000000000000⟩ :=
  fork (s:=⟨6,0x4828140a0907,5,0x1000100000000000000000000⟩) (includeChild 80 n03427 (includeChild 96 n03428 (noneLeft _))) (by decide +kernel)
theorem n03430 : Solved ⟨7,0x605028140a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x605028140a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03429 : Solved ⟨6,0x5028140a0907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5028140a0907,5,0x1000000000000000000000000⟩) (includeChild 96 n03430 (noneLeft _)) (by decide +kernel)
theorem n03431 : Solved ⟨6,0x6028140a0907,5,0x0⟩ :=
  fork (s:=⟨6,0x6028140a0907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03411 : Solved ⟨5,0x28140a0907,6,0x1000101160001000000000000⟩ :=
  fork (s:=⟨5,0x28140a0907,6,0x1000101160001000000000000⟩) (includeChild 48 n03412 (includeChild 65 n03423 (includeChild 66 n03424 (includeChild 68 n03425 (includeChild 72 n03426 (includeChild 80 n03429 (includeChild 96 n03431 (noneLeft _)))))))) (by decide +kernel)
theorem n03433 : Solved ⟨6,0x4130140a0907,5,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03434 : Solved ⟨6,0x4230140a0907,5,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03435 : Solved ⟨6,0x4430140a0907,5,0x1000101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03436 : Solved ⟨6,0x4830140a0907,5,0x1000100000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03438 : Solved ⟨7,0x605030140a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x605030140a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03437 : Solved ⟨6,0x5030140a0907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5030140a0907,5,0x1000000000000000000000000⟩) (includeChild 96 n03438 (noneLeft _)) (by decide +kernel)
theorem n03439 : Solved ⟨6,0x6030140a0907,5,0x0⟩ :=
  fork (s:=⟨6,0x6030140a0907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03432 : Solved ⟨5,0x30140a0907,6,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x30140a0907,6,0x1000101160000000000000000⟩) (includeChild 65 n03433 (includeChild 66 n03434 (includeChild 68 n03435 (includeChild 72 n03436 (includeChild 80 n03437 (includeChild 96 n03439 (noneLeft _))))))) (by decide +kernel)
theorem n03440 : Solved ⟨5,0x41140a0907,6,0x1000101140000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03441 : Solved ⟨5,0x42140a0907,6,0x1000101100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03442 : Solved ⟨5,0x44140a0907,6,0x1000101000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03443 : Solved ⟨5,0x48140a0907,6,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03444 : Solved ⟨5,0x50140a0907,6,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03445 : Solved ⟨5,0x60140a0907,6,0x0⟩ :=
  fork (s:=⟨5,0x60140a0907,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03292 : Solved ⟨4,0x140a0907,7,0x1000101160001011601000000⟩ :=
  fork (s:=⟨4,0x140a0907,7,0x1000101160001011601000000⟩) (includeChild 24 n03293 (includeChild 33 n03379 (includeChild 34 n03380 (includeChild 36 n03381 (includeChild 40 n03411 (includeChild 48 n03432 (includeChild 65 n03440 (includeChild 66 n03441 (includeChild 68 n03442 (includeChild 72 n03443 (includeChild 80 n03444 (includeChild 96 n03445 (noneLeft _))))))))))))) (by decide +kernel)
theorem n03447 : Solved ⟨5,0x21180a0907,6,0x1000101160001011400000000⟩ :=
  smaller 0x34210 0x6453210 3 (by decide +kernel)
theorem n03448 : Solved ⟨5,0x22180a0907,6,0x1000101160001011000000000⟩ :=
  smaller 0x34210 0x6453210 3 (by decide +kernel)
theorem n03449 : Solved ⟨5,0x24180a0907,6,0x1000101160001010000000000⟩ :=
  smaller 0x34210 0x6453210 3 (by decide +kernel)
theorem n03452 : Solved ⟨7,0x413028180a0907,4,0x1000101140000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03453 : Solved ⟨7,0x423028180a0907,4,0x1000101100000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03454 : Solved ⟨7,0x443028180a0907,4,0x1000101000000000000000000⟩ :=
  smaller 0x5463210 0x5643210 4 (by decide +kernel)
theorem n03455 : Solved ⟨7,0x483028180a0907,4,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n03457 : Solved ⟨8,0x60503028180a0907,3,0x0⟩ :=
  fork (s:=⟨8,0x60503028180a0907,3,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03456 : Solved ⟨7,0x503028180a0907,4,0x1000000000000000000000000⟩ :=
  fork (s:=⟨7,0x503028180a0907,4,0x1000000000000000000000000⟩) (includeChild 96 n03457 (noneLeft _)) (by decide +kernel)
theorem n03458 : Solved ⟨7,0x603028180a0907,4,0x0⟩ :=
  smaller 0x6534210 0x6453210 6 (by decide +kernel)
theorem n03451 : Solved ⟨6,0x3028180a0907,5,0x1000101160000000000000000⟩ :=
  fork (s:=⟨6,0x3028180a0907,5,0x1000101160000000000000000⟩) (includeChild 65 n03452 (includeChild 66 n03453 (includeChild 68 n03454 (includeChild 72 n03455 (includeChild 80 n03456 (includeChild 96 n03458 (noneLeft _))))))) (by decide +kernel)
theorem n03459 : Solved ⟨6,0x4128180a0907,5,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03460 : Solved ⟨6,0x4228180a0907,5,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03461 : Solved ⟨6,0x4428180a0907,5,0x1000101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03462 : Solved ⟨6,0x4828180a0907,5,0x1000100000000000000000000⟩ :=
  overfull 3 (by decide +kernel)
theorem n03464 : Solved ⟨7,0x605028180a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x605028180a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03463 : Solved ⟨6,0x5028180a0907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5028180a0907,5,0x1000000000000000000000000⟩) (includeChild 96 n03464 (noneLeft _)) (by decide +kernel)
theorem n03465 : Solved ⟨6,0x6028180a0907,5,0x0⟩ :=
  smaller 0x534210 0x6453210 5 (by decide +kernel)
theorem n03450 : Solved ⟨5,0x28180a0907,6,0x1000101160001000000000000⟩ :=
  fork (s:=⟨5,0x28180a0907,6,0x1000101160001000000000000⟩) (includeChild 48 n03451 (includeChild 65 n03459 (includeChild 66 n03460 (includeChild 68 n03461 (includeChild 72 n03462 (includeChild 80 n03463 (includeChild 96 n03465 (noneLeft _)))))))) (by decide +kernel)
theorem n03467 : Solved ⟨6,0x4130180a0907,5,0x1000101140000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03468 : Solved ⟨6,0x4230180a0907,5,0x1000101100000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03469 : Solved ⟨6,0x4430180a0907,5,0x1000101000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03470 : Solved ⟨6,0x4830180a0907,5,0x1000100000000000000000000⟩ :=
  smaller 0x453210 0x5643210 4 (by decide +kernel)
theorem n03472 : Solved ⟨7,0x605030180a0907,4,0x0⟩ :=
  fork (s:=⟨7,0x605030180a0907,4,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03471 : Solved ⟨6,0x5030180a0907,5,0x1000000000000000000000000⟩ :=
  fork (s:=⟨6,0x5030180a0907,5,0x1000000000000000000000000⟩) (includeChild 96 n03472 (noneLeft _)) (by decide +kernel)
theorem n03473 : Solved ⟨6,0x6030180a0907,5,0x0⟩ :=
  fork (s:=⟨6,0x6030180a0907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03466 : Solved ⟨5,0x30180a0907,6,0x1000101160000000000000000⟩ :=
  fork (s:=⟨5,0x30180a0907,6,0x1000101160000000000000000⟩) (includeChild 65 n03467 (includeChild 66 n03468 (includeChild 68 n03469 (includeChild 72 n03470 (includeChild 80 n03471 (includeChild 96 n03473 (noneLeft _))))))) (by decide +kernel)
theorem n03474 : Solved ⟨5,0x41180a0907,6,0x1000101140000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03475 : Solved ⟨5,0x42180a0907,6,0x1000101100000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03476 : Solved ⟨5,0x44180a0907,6,0x1000101000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03477 : Solved ⟨5,0x48180a0907,6,0x1000100000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03478 : Solved ⟨5,0x50180a0907,6,0x1000000000000000000000000⟩ :=
  smaller 0x43210 0x5643210 4 (by decide +kernel)
theorem n03479 : Solved ⟨5,0x60180a0907,6,0x0⟩ :=
  fork (s:=⟨5,0x60180a0907,6,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03446 : Solved ⟨4,0x180a0907,7,0x1000101160001011600000000⟩ :=
  fork (s:=⟨4,0x180a0907,7,0x1000101160001011600000000⟩) (includeChild 33 n03447 (includeChild 34 n03448 (includeChild 36 n03449 (includeChild 40 n03450 (includeChild 48 n03466 (includeChild 65 n03474 (includeChild 66 n03475 (includeChild 68 n03476 (includeChild 72 n03477 (includeChild 80 n03478 (includeChild 96 n03479 (noneLeft _)))))))))))) (by decide +kernel)
theorem n03480 : Solved ⟨4,0x210a0907,7,0x1000101160001011400000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n03481 : Solved ⟨4,0x220a0907,7,0x1000101160001011000000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n03482 : Solved ⟨4,0x240a0907,7,0x1000101160001010000000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n03483 : Solved ⟨4,0x280a0907,7,0x1000101160001000000000000⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n03485 : Solved ⟨5,0x41300a0907,6,0x1000101140000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03486 : Solved ⟨5,0x42300a0907,6,0x1000101100000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03487 : Solved ⟨5,0x44300a0907,6,0x1000101000000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03488 : Solved ⟨5,0x48300a0907,6,0x1000100000000000000000000⟩ :=
  smaller 0x34210 0x5643210 3 (by decide +kernel)
theorem n03490 : Solved ⟨6,0x6050300a0907,5,0x0⟩ :=
  fork (s:=⟨6,0x6050300a0907,5,0x0⟩) (noneLeft _) (by decide +kernel)
theorem n03489 : Solved ⟨5,0x50300a0907,6,0x1000000000000000000000000⟩ :=
  fork (s:=⟨5,0x50300a0907,6,0x1000000000000000000000000⟩) (includeChild 96 n03490 (noneLeft _)) (by decide +kernel)
theorem n03491 : Solved ⟨5,0x60300a0907,6,0x0⟩ :=
  smaller 0x43210 0x6453210 4 (by decide +kernel)
theorem n03484 : Solved ⟨4,0x300a0907,7,0x1000101160000000000000000⟩ :=
  fork (s:=⟨4,0x300a0907,7,0x1000101160000000000000000⟩) (includeChild 65 n03485 (includeChild 66 n03486 (includeChild 68 n03487 (includeChild 72 n03488 (includeChild 80 n03489 (includeChild 96 n03491 (noneLeft _))))))) (by decide +kernel)
theorem n03492 : Solved ⟨4,0x410a0907,7,0x1000101140000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03493 : Solved ⟨4,0x420a0907,7,0x1000101100000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03494 : Solved ⟨4,0x440a0907,7,0x1000101000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03495 : Solved ⟨4,0x480a0907,7,0x1000100000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03496 : Solved ⟨4,0x500a0907,7,0x1000000000000000000000000⟩ :=
  smaller 0x3210 0x5643210 3 (by decide +kernel)
theorem n03497 : Solved ⟨4,0x600a0907,7,0x0⟩ :=
  smaller 0x3210 0x6453210 3 (by decide +kernel)
theorem n03498 : Solved ⟨3,0xc0907,8,0x1000101160001011601160000⟩ :=
  smaller 0x210 0x6543120 2 (by decide +kernel)
end Prism.Frontier
end
