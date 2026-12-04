{- |
Module      : MergeSortParallel
Description : Parallel merge sort for integer lists
Author      : João Rodrigues
-}
-- to run with 8 threads use freest +RTS -N8 -RTS merge-sort-parallel.fst
{-# INCLUDE "../merge-sort-core.fst" #-}

chunkCount : Int
chunkCount = 8

parallelMergeSort : Int -> Int -> [Int] -> [Int]
parallelMergeSort chunks count values
    | chunks <= 1 || count <= 1 = mergeSort values
    | otherwise =
        let (left, right) = split values in
        let leftCount = (count + 1) / 2 in
        let rightCount = count / 2 in
        let leftChunks = chunks / 2 in
        let rightChunks = chunks - leftChunks in
        let child = forkWith sortWorker in
        let child = send (leftChunks, leftCount, left) child in
        let rightSorted = parallelMergeSort rightChunks rightCount right in
        let leftSorted = receiveAndWait @[Int] child in
        merge leftSorted rightSorted
    where
        sortWorker : (?(Int, Int, [Int]); ![Int]; Close) -> ()
        sortWorker c =
            let ((chunks, count, values), c) = receive c in
            let sorted = parallelMergeSort chunks count values in
            sendAndClose sorted c

main : ()
main = print (parallelMergeSort chunkCount 10 exampleValues)
