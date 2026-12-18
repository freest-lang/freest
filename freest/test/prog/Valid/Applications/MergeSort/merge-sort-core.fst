{- |
Module      : MergeSortCore
Description : Core functions for sorting integer lists with merge sort
Author      : João Rodrigues
-}

split : [Int] -> ([Int], [Int])
split xs = splitAt ((length xs + 1) / 2) xs

merge : [Int] -> [Int] -> [Int]
merge [] ys = ys
merge xs [] = xs
merge (x :: xs) (y :: ys) =
    if x <= y
    then x :: merge xs (y :: ys)
    else y :: merge (x :: xs) ys

mergeSort : [Int] -> [Int]
mergeSort [] = []
mergeSort [x] = [x]
mergeSort xs =
    let (left, right) = split xs in
    merge (mergeSort left) (mergeSort right)

exampleValues : [Int]
exampleValues = [42, 7, 19, 3, 25, 1, 16, 8, 31, 12]
